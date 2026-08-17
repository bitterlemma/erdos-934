/-
Erdős problem #934 — DIMACS emission from `H34.Encode.encode`.

The certificates are regenerated against *this* output, so this file is the one
place where the trust base picks up Lean's compiler rather than its kernel.  The
mitigation is that what is trusted here is a printer for a list of integers,
auditable by inspection and cross-checkable by re-parsing.

Deliberately a script rather than a `lake` executable target, so that adding an
emitter never touches the file that defines the build.

    lake env lean --run emit.lean one <n₁> <n₂> <n₃> <out.cnf>
    lake env lean --run emit.lean all <outdir>
    lake env lean --run emit.lean nocountall <outdir>
    lake env lean --run emit.lean check <n₁> <n₂> <n₃> <file.cnf>   -- re-parse and compare
    lake env lean --run emit.lean checkall <dir>
    lake env lean --run emit.lean nocount <n₁> <n₂> <n₃> <out.cnf>
    lake env lean --run emit.lean <k> <n₁> <n₂> <n₃> <out.cnf>      -- edge floor k

**Emit the sweep with `all`, not with 123 invocations of `one`.**  Peak RSS is
~5.9 GB and almost all of it is importing Mathlib, not the formula: the largest
profile (1 079 369 clauses) costs only ~180 MB more than the smallest (179 793).
So the per-cube marginal cost is seconds, the per-*process* cost is 5.7 GB, and
running emitters concurrently would multiply the wrong number.

`nocount` drops the edge-count floor.  That formula must be **satisfiable**, and
its models are graphs the encoder accepts — the empirical control on the
direction of error that actually matters (an over-constrained encoder returns
UNSAT for free).  It is evidence, not the completeness proof.
-/
import H34.Encode
import H34.ProfilesThree

open H34

/-- Render one clause as a DIMACS line. -/
def clauseLine (c : List ℤ) : String :=
  String.intercalate " " (c.map toString) ++ " 0\n"

/-- Write the clauses in chunks, assembling each chunk with `String.join` on a
reversed accumulator.  `String.append` copies, so folding lines onto a growing
buffer one at a time is quadratic in the chunk size. -/
partial def writeClauses (h : IO.FS.Handle) (chunk : Nat) :
    List (List ℤ) → List String → Nat → IO Unit
  | [], acc, _ => h.putStr (String.join acc.reverse)
  | c :: rest, acc, k => do
    let acc := clauseLine c :: acc
    if k + 1 ≥ chunk then
      h.putStr (String.join acc.reverse)
      writeClauses h chunk rest [] 0
    else
      writeClauses h chunk rest acc (k + 1)

/-- `encode` with the edge-count floor removed. -/
def encodeNoCount (p : ℕ × ℕ × ℕ) : List (List ℤ) :=
  let pairs := Encode.edgePairs p
  let m := pairs.length
  Encode.famBase p m ++ Encode.famParent p m ++ Encode.famDeg p m ++ Encode.famFmd p m ++
    Encode.famMpDef p m ++ Encode.famMpMono p m ++ Encode.famPT p m ++ Encode.famPairs p m pairs

/-- `encode` with the edge-count floor moved to `k`.  Only the emitter uses this:
`Encode.encode` fixes `71`, and the completeness theorem is about that.  At
`k = 70` and O₄'s own layer profile `(6,18,9)` the formula must be
**satisfiable**, since O₄ is a `70`-edge witness — which is the control that
discriminates an over-constrained encoder from an empty profile. -/
def encodeFloor (k : ℕ) (p : ℕ × ℕ × ℕ) : List (List ℤ) :=
  let pairs := Encode.edgePairs p
  let m := pairs.length
  Encode.famBase p m ++ Encode.famParent p m ++ Encode.famDeg p m ++ Encode.famFmd p m ++
    Cnf.atLeastSeq (fun i j => Vars.code (Encode.N p) m (.sEc i j)) k
      (pairs.map fun q => Encode.eL p m q.1 q.2) ++
    Encode.famMpDef p m ++ Encode.famMpMono p m ++ Encode.famPT p m ++ Encode.famPairs p m pairs

def emitFormula (p : ℕ × ℕ × ℕ) (f : List (List ℤ)) (path : System.FilePath) : IO Unit := do
  let nvars := Encode.encodeNumVars p
  let nclauses := f.length
  IO.println s!"{p.1} {p.2.1} {p.2.2}  n={Encode.N p}  vars={nvars}  clauses={nclauses}"
  IO.FS.withFile path .write fun h => do
    h.putStr s!"p cnf {nvars} {nclauses}\n"
    writeClauses h 4096 f [] 0

def cubeName (p : ℕ × ℕ × ℕ) : String := s!"cube_n1_{p.1}_n2_{p.2.1}_n3_{p.2.2}.cnf"

/-! ### Reading the emission back

Emission relocates a trust assumption rather than removing one — the kernel no
longer has to see the formula, but a printer now stands between `encode` and the
refutation.  The relocation is auditable: re-parse the emitted file and compare
against `encode p` by compiled evaluation.  This is that re-parse.  It closes the loop the emitter
opens: what a certificate refutes is a file, and this says the file *is*
`encode p`, clause for clause and in order. -/

/-- Parse one DIMACS clause line back into a literal list, checking the
terminating `0`.  `none` on anything malformed, which is itself a mismatch. -/
def parseClause (l : String) : Option (List Int) :=
  let toks := (l.splitOn " ").filter (· ≠ "")
  let nums := toks.map String.toInt?
  if nums.any Option.isNone then none
  else match (nums.filterMap id).reverse with
    | 0 :: rest => some rest.reverse
    | _ => none

/-- Compare a written file against a given formula.  Exit code 0 only if the
header, the clause count, and every clause in order agree.  Taking the formula as
an argument is what lets the same audit run at `(d, mfloor) = (3, 23)`. -/
def checkFileGen (p : ℕ × ℕ × ℕ) (expected : List (List ℤ)) (path : System.FilePath) :
    IO UInt32 := do
  let raw ← IO.FS.lines path
  let lines := if raw.size > 0 && raw[raw.size - 1]! == "" then raw.pop else raw
  let want := s!"p cnf {Encode.encodeNumVars p} {expected.length}"
  if lines.size == 0 then
    IO.println "MISMATCH: empty file"
    return 1
  if lines[0]! != want then
    IO.println s!"MISMATCH header: got {lines[0]!}, want {want}"
    return 1
  if lines.size - 1 != expected.length then
    IO.println s!"MISMATCH clause count: file {lines.size - 1}, encode {expected.length}"
    return 1
  let mut i : Nat := 0
  let mut bad : Nat := 0
  let mut firstBad : String := ""
  for c in expected do
    match parseClause lines[i + 1]! with
    | none =>
      if bad == 0 then firstBad := s!"line {i + 2} unparseable: {lines[i + 1]!}"
      bad := bad + 1
    | some d =>
      if d != c then
        if bad == 0 then firstBad := s!"line {i + 2}: file {d}, encode {c}"
        bad := bad + 1
    i := i + 1
  if bad == 0 then
    IO.println s!"OK {p.1} {p.2.1} {p.2.2}: {expected.length} clauses, header and all clauses match"
    return 0
  else
    IO.println s!"MISMATCH: {bad} clauses differ; first: {firstBad}"
    return 1

/-- The `d = 4` audit: the file is `Encode.encode p`. -/
def checkFile (p : ℕ × ℕ × ℕ) (path : System.FilePath) : IO UInt32 :=
  checkFileGen p (Encode.encode p) path

/-- The `d = 3` audit: the file is `Encode.encodeP 3 23 p`, the formula whose
unsatisfiability `H34.Complete` reasons about at the `h₃(3) = 23` control. -/
def checkFile3 (p : ℕ × ℕ × ℕ) (path : System.FilePath) : IO UInt32 :=
  checkFileGen p (Encode.encodeP 3 23 p) path

def main (args : List String) : IO UInt32 := do
  match args with
  | ["all3", outdir] => do
    IO.FS.createDirAll outdir
    let ps := survivingProfilesThree
    IO.println s!"emitting {ps.length} cubes of the d = 3 control into {outdir}"
    for p in ps do
      emitFormula p (Encode.encodeP 3 23 p) (System.FilePath.mk outdir / cubeName p)
    return 0
  | ["checkall3", dir] => do
    let ps := survivingProfilesThree
    let mut bad : Nat := 0
    for p in ps do
      let rc ← checkFile3 p (System.FilePath.mk dir / cubeName p)
      if rc != 0 then bad := bad + 1
    IO.println s!"checked {ps.length} cubes; {bad} mismatched"
    return (if bad == 0 then 0 else 1)
  | ["checkall", dir] => do
    let ps := survivingProfiles
    let mut bad : Nat := 0
    for p in ps do
      let rc ← checkFile p (System.FilePath.mk dir / cubeName p)
      if rc != 0 then bad := bad + 1
    IO.println s!"checked {ps.length} cubes; {bad} mismatched"
    return (if bad == 0 then 0 else 1)
  | ["nocountall", outdir] => do
    IO.FS.createDirAll outdir
    let ps := survivingProfiles
    IO.println s!"emitting {ps.length} floor-free cubes into {outdir}"
    for p in ps do
      emitFormula p (encodeNoCount p) (System.FilePath.mk outdir / cubeName p)
    return 0
  | ["all", outdir] => do
    IO.FS.createDirAll outdir
    let ps := survivingProfiles
    IO.println s!"emitting {ps.length} cubes into {outdir}"
    for p in ps do
      emitFormula p (Encode.encode p) (System.FilePath.mk outdir / cubeName p)
    return 0
  | [mode, a, b, c, out] => do
    match a.toNat?, b.toNat?, c.toNat? with
    | some n₁, some n₂, some n₃ => do
      let p := (n₁, n₂, n₃)
      match mode with
      | "one" => emitFormula p (Encode.encode p) out; return 0
      | "nocount" => emitFormula p (encodeNoCount p) out; return 0
      | "check" => checkFile p out
      | _ =>
        match mode.toNat? with
        | some k => do emitFormula p (encodeFloor k p) out; return 0
        | none => do IO.eprintln s!"unknown mode {mode}"; return 1
    | _, _, _ => do
      IO.eprintln "profile components must be natural numbers"
      return 1
  | _ => do
    IO.eprintln "usage: emit.lean (one|nocount) <n1> <n2> <n3> <out.cnf> | all <outdir>"
    return 1
