/-
Erdős problem #934 — the encoder, in Lean.

This is the definition the certificates are regenerated against, and it inverts
the usual direction of trust.  Rather than proving a Lean encoder *equal* to what
an external generator emits — an equality over up to 1 069 579 clauses, which is
exactly the regime the kernel cannot reach, since it would have to hold a formula
of that size as a reified term — we define the encoding here, prove completeness
against **this** definition, emit DIMACS from it by compiled evaluation, and
refute the emitted files.  Nothing in the completeness proof ever
reifies the clause list, so the wall does not apply.

WHAT IT ENCODES.  The parameters are the sweep's, read off the call site in
`independent/cube_and_conquer_lrat.py` rather than `layered.py`'s defaults: `d = 4`,
`m_atleast = 71`, `force_max_deg = 4`, `symmetry = True`, and
`min_layer = (n₁,n₂,n₃)` equal to the block sizes.

That last one is why there are eight clause families here and not nine.
`min_layer` unit-forces every `used` variable true, so of `layered.py`'s
used/prefix family only "every vertex has a parent" survives with content; the
rest (`[-e(v,w), used[v]]`, the prefix clauses, the unit clauses) become
tautologies under the forced assignment.  Dropping them *weakens* the formula, so
an UNSAT of what is emitted here is a strictly stronger statement than an UNSAT
of `layered.py`'s output, and the whole used-vertex symmetry-breaking argument —
which `Canonical.lean` would otherwise have had to justify — disappears with
them.

WHAT DIFFERS FROM the Python encoder (`independent/layered.py`), deliberately,
and why it is safe:

* `P` and `T` variables are generated for *every* pair `i < j`, not only for the
  pairs `layered.py` computes into its `need` set.  A pair with no witness gets
  the unit clause `[-P i j]`, which is satisfied by setting `P i j` false — and
  `assign` does exactly that, since it defines `P i j` to be the truth of the
  body.  This removes a set-valued precomputation from the definition at the cost
  of a few thousand clauses.
* neighbour lists are in increasing order rather than the Python encoder's
  insertion order.  Both the counter clauses and `assign`'s prefix counts read
  the same list, so the order is immaterial to completeness; clause order is
  re-measured against the emitted files rather than assumed.

IN-RANGE VARIABLES — what is proved and what is not, stated exactly, because an
earlier version of this comment promised a lemma that does not exist.

`Vars.code_inj` needs every variable it is applied to to be `Vars.Ok`, and every
such obligation *is* discharged — but in `Complete.lean`, inline at each use
site, not by a blanket `Encode.ok_*` lemma here.  There is no theorem in this
development saying "every literal of `encode p` is below `encodeNumVars p`".

That gap is worth naming because it is not covered by the emitter's audit either:
`emit.lean checkall` re-parses each file and compares it to `encode p` clause for
clause, but its header check is a string equality against what `encode` declares,
so a family emitting an out-of-range variable would pass the audit.

It is, however, covered by CaDiCaL's own parser, which rejects such a file rather
than solving it:

    cadical: error: …:3: parse error: literal 999 exceeds maximum variable 3

All 123 cubes parse and solve, so for the 123 emitted files the property holds by
that check.  Proving it in general is a genuine cleanup item, not a gap in the
main theorem: `cubesUnsat_of_encode` is a statement about `encode p`, not about
any file, and does not depend on it.
-/
import H34.Cnf
import H34.Vars
import H34.Canonical

namespace H34

namespace Encode

open Vars

/-! ### The layout -/

/-- Vertex count of the profile.  Definitionally `Canonical.size p.1 p.2.1 p.2.2`. -/
def N (p : ℕ × ℕ × ℕ) : ℕ := 2 + p.1 + p.2.1 + p.2.2

/-- The block a raw vertex index lies in — `Canonical.blockIdx` at this profile. -/
def blk (p : ℕ × ℕ × ℕ) (i : ℕ) : ℕ := Canonical.blockIdx p.1 p.2.1 i

/-- Where block `k` starts.  Blocks `0,1,2,3` are `{0,1}`, the `n₁`, the `n₂` and
the `n₃`; anything from `4` on is empty at the top. -/
def bstart (p : ℕ × ℕ × ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 2 + p.1
  | 3 => 2 + p.1 + p.2.1
  | _ => N p

/-- The vertices of block `k`, in increasing order. -/
def blockRange (p : ℕ × ℕ × ℕ) (k : ℕ) : List ℕ :=
  List.range' (bstart p k) (bstart p (k + 1) - bstart p k)

/-- The pairs that get an edge variable: `i < j`, layers consecutive or equal,
and not both in the top layer (which the reduction lemma proves independent).
Since `blk` is monotone and `i < j`, "both in layer 3" is just `blk i = 3`. -/
def allowed (p : ℕ × ℕ × ℕ) (i j : ℕ) : Bool :=
  decide (i < j) && decide (j < N p) && decide (blk p j ≤ blk p i + 1) && decide (blk p i ≠ 3)

/-- `allowed` on an unordered pair. -/
def adjAllowed (p : ℕ × ℕ × ℕ) (i j : ℕ) : Bool := allowed p (min i j) (max i j)

/-- Every edge variable, in the order `layered.py` builds them. -/
def edgePairs (p : ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  (List.range (N p)).flatMap fun i =>
    ((List.range (N p)).filter fun j => allowed p i j).map fun j => (i, j)

/-- The vertices `v` could be adjacent to. -/
def nbrs (p : ℕ × ℕ × ℕ) (v : ℕ) : List ℕ :=
  (List.range (N p)).filter fun w => adjAllowed p v w

/-! ### Literals

`m` is the edge-variable count, threaded explicitly so that `encode` computes it
once: it appears in `Vars.code` only through the `sEc` block's stride, but a
recomputation per literal would make emission quadratic in the formula size. -/

/-- The edge variable of the unordered pair `{i,j}`. -/
def eV (p : ℕ × ℕ × ℕ) (m i j : ℕ) : ℕ := code (N p) m (.E (min i j) (max i j))

/-- `E {i,j}` as a positive literal. -/
def eL (p : ℕ × ℕ × ℕ) (m i j : ℕ) : ℤ := Cnf.pos (eV p m i j)

/-- `E {i,j}` as a negative literal. -/
def eNL (p : ℕ × ℕ × ℕ) (m i j : ℕ) : ℤ := Cnf.neg (eV p m i j)

/-- "`q` is the least-index parent of `v`". -/
def mpV (p : ℕ × ℕ × ℕ) (m v q : ℕ) : ℕ := code (N p) m (.mp v q)

/-- "`dist(i,j) ≤ 2` is justified". -/
def pV (p : ℕ × ℕ × ℕ) (m i j : ℕ) : ℕ := code (N p) m (.P (min i j) (max i j))

/-- "`c` is a common neighbour of `i` and `j`". -/
def tV (p : ℕ × ℕ × ℕ) (m i j c : ℕ) : ℕ := code (N p) m (.T (min i j) (max i j) c)

/-! ### The eight clause families -/

/-- 1. The base edge is present. -/
def famBase (p : ℕ × ℕ × ℕ) (m : ℕ) : List (List ℤ) := [[eL p m 0 1]]

/-- 2. Every vertex outside the base layer has a parent one block down.  This is
all that survives of `layered.py`'s used/prefix family once `min_layer` forces
every vertex used. -/
def famParent (p : ℕ × ℕ × ℕ) (m : ℕ) : List (List ℤ) :=
  (List.range 3).flatMap fun k =>
    (blockRange p (k + 1)).map fun v =>
      (blockRange p k).map fun q => eL p m q v

/-- 3. Every degree is at most `4`. -/
def famDeg (p : ℕ × ℕ × ℕ) (m : ℕ) : List (List ℤ) :=
  (List.range (N p)).flatMap fun v =>
    Cnf.atMost (fun i j => code (N p) m (.sDeg v i j)) 4 ((nbrs p v).map fun w => eL p m v w)

/-- 4. Vertex `0` has degree at least `4` (`force_max_deg`).  The WLOG is
discharged by the counting bound: `Δ ≤ 3` caps the edge count at `29 < 71`. -/
def famFmd (p : ℕ × ℕ × ℕ) (m : ℕ) : List (List ℤ) :=
  Cnf.atLeastSeq (fun i j => code (N p) m (.sFmd i j)) 4 ((nbrs p 0).map fun w => eL p m 0 w)

/-- 5. At least `71` edges.

`atLeastSeq`, not `atLeast`.  `Cnf.atLeast` is at-most-on-negated-literals, so
it runs the counter to `|L| - k`: at `k = 71` over the full `1261` edge literals
that is `|L|·(|L|-k) ≈ 1.5M` counter cells and roughly `3M` clauses — about
three times the entire PySAT formula (`1 069 579` clauses).  The direct counter
runs forwards to `k` and asserts the top cell, costing `|L|·k`, which is what
PySAT emits (measured: `84 490` auxiliary variables at this bound).

No `Vars.lean` change is needed for the swap: `atLeastSeq` indexes cells by
`i < |L| ≤ nE` and `j ≤ k = 71`, and `Vars.Ok` already permits `j < nE + 1` with
`nE ≥ 436` on every profile.  The unused cells are simply never referenced, and
dead variables cost nothing — measured at 0.8% on the hardest cube under a 15×
sparse renumbering, inside run-to-run variance. -/
def famEdgeCount (p : ℕ × ℕ × ℕ) (m : ℕ) (pairs : List (ℕ × ℕ)) : List (List ℤ) :=
  Cnf.atLeastSeq (fun i j => code (N p) m (.sEc i j)) 71 (pairs.map fun q => eL p m q.1 q.2)

/-- 6a. The defining clauses of `mp`: `mp v q` implies `q` is a parent of `v` and
no earlier vertex of the previous block is, and conversely. -/
def famMpDef (p : ℕ × ℕ × ℕ) (m : ℕ) : List (List ℤ) :=
  (List.range 3).flatMap fun k =>
    (blockRange p (k + 1)).flatMap fun v =>
      (blockRange p k).flatMap fun q =>
        ([Cnf.neg (mpV p m v q), eL p m q v] ::
          (List.range' (bstart p k) (q - bstart p k)).map fun r =>
            [Cnf.neg (mpV p m v q), eNL p m r v]) ++
        [(eNL p m q v :: (List.range' (bstart p k) (q - bstart p k)).map fun r => eL p m r v) ++
          [Cnf.pos (mpV p m v q)]]

/-- 6b. Least-index parent is non-decreasing along each block. -/
def famMpMono (p : ℕ × ℕ × ℕ) (m : ℕ) : List (List ℤ) :=
  (List.range 3).flatMap fun k =>
    (List.range' (bstart p (k + 1)) (bstart p (k + 2) - bstart p (k + 1) - 1)).flatMap fun v =>
      (blockRange p k).flatMap fun q =>
        (List.range' (bstart p k) (q - bstart p k)).map fun r =>
          [Cnf.neg (mpV p m v q), Cnf.neg (mpV p m (v + 1) r)]

/-- 7. The one-directional distance encoding: `P i j` is only true if some
witness is, and `T i j c` is only true if `c` really is a common neighbour. -/
def famPT (p : ℕ × ℕ × ℕ) (m : ℕ) : List (List ℤ) :=
  (List.range (N p)).flatMap fun i =>
    (List.range' (i + 1) (N p - (i + 1))).flatMap fun j =>
      ((List.range (N p)).filter fun c => adjAllowed p i c && adjAllowed p c j).flatMap
          (fun c => [[Cnf.neg (tV p m i j c), eL p m i c], [Cnf.neg (tV p m i j c), eL p m c j]]) ++
        [(Cnf.neg (pV p m i j) :: (if adjAllowed p i j then [eL p m i j] else [])) ++
          ((List.range (N p)).filter fun c => adjAllowed p i c && adjAllowed p c j).map
            fun c => Cnf.pos (tV p m i j c)]

/-- Unordered pairs of list entries, in the order `layered.py` iterates them. -/
def unorderedPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: r => (r.map fun y => (x, y)) ++ unorderedPairs r

/-- 8. Tightness: two vertex-disjoint edges have endpoints at distance `≤ 2`. -/
def famPairs (p : ℕ × ℕ × ℕ) (m : ℕ) (pairs : List (ℕ × ℕ)) : List (List ℤ) :=
  (unorderedPairs pairs).filterMap fun e =>
    if e.1.1 = e.2.1 ∨ e.1.1 = e.2.2 ∨ e.1.2 = e.2.1 ∨ e.1.2 = e.2.2 then none
    else
      some [eNL p m e.1.1 e.1.2, eNL p m e.2.1 e.2.2,
        Cnf.pos (pV p m e.1.1 e.2.1), Cnf.pos (pV p m e.1.1 e.2.2),
        Cnf.pos (pV p m e.1.2 e.2.1), Cnf.pos (pV p m e.1.2 e.2.2)]

/-- **The encoder.**  `pairs` and `m` are bound once so that emission is linear in
the formula size. -/
def encode (p : ℕ × ℕ × ℕ) : List (List ℤ) :=
  let pairs := edgePairs p
  let m := pairs.length
  famBase p m ++ famParent p m ++ famDeg p m ++ famFmd p m ++ famEdgeCount p m pairs ++
    famMpDef p m ++ famMpMono p m ++ famPT p m ++ famPairs p m pairs

/-! ### The same encoder, parameterised

`h₃(3) = 23` is the same construction at `(d, mfloor) = (3, 23)`.  The three
families that mention either constant are restated with it as an argument, and
the `(4, 71)` versions above are recovered definitionally — `rfl`, so every proof
about `encode` keeps working untouched.  The other six families mention neither:
they are about the layout and about `t = 3`, both shared.

CAPACITY.  `Vars.Ok` gives the `sDeg` counter `j < 5`, i.e. `d + 1` at `d = 4`, so
this parameterisation is sound for `d ≤ 4` and that side condition is carried
explicitly by the completeness lemmas.  Supporting `d > 4` would mean making the
stride in `Vars.payload` a parameter too — mechanical, and not needed for either
published control. -/

/-- Family 3, with the degree cap as a parameter. -/
def famDegP (d : ℕ) (p : ℕ × ℕ × ℕ) (m : ℕ) : List (List ℤ) :=
  (List.range (N p)).flatMap fun v =>
    Cnf.atMost (fun i j => code (N p) m (.sDeg v i j)) d ((nbrs p v).map fun w => eL p m v w)

/-- Family 4, with the forced degree of vertex `0` as a parameter. -/
def famFmdP (d : ℕ) (p : ℕ × ℕ × ℕ) (m : ℕ) : List (List ℤ) :=
  Cnf.atLeastSeq (fun i j => code (N p) m (.sFmd i j)) d ((nbrs p 0).map fun w => eL p m 0 w)

/-- Family 5, with the edge floor as a parameter. -/
def famEdgeCountP (mfloor : ℕ) (p : ℕ × ℕ × ℕ) (m : ℕ) (pairs : List (ℕ × ℕ)) : List (List ℤ) :=
  Cnf.atLeastSeq (fun i j => code (N p) m (.sEc i j)) mfloor (pairs.map fun q => eL p m q.1 q.2)

/-- **The parameterised encoder.**  `encodeP 4 71 = encode`, definitionally. -/
def encodeP (d mfloor : ℕ) (p : ℕ × ℕ × ℕ) : List (List ℤ) :=
  let pairs := edgePairs p
  let m := pairs.length
  famBase p m ++ famParent p m ++ famDegP d p m ++ famFmdP d p m ++
    famEdgeCountP mfloor p m pairs ++
    famMpDef p m ++ famMpMono p m ++ famPT p m ++ famPairs p m pairs

theorem famDeg_eq (p : ℕ × ℕ × ℕ) (m : ℕ) : famDeg p m = famDegP 4 p m := rfl

theorem famFmd_eq (p : ℕ × ℕ × ℕ) (m : ℕ) : famFmd p m = famFmdP 4 p m := rfl

theorem famEdgeCount_eq (p : ℕ × ℕ × ℕ) (m : ℕ) (pairs : List (ℕ × ℕ)) :
    famEdgeCount p m pairs = famEdgeCountP 71 p m pairs := rfl

theorem encode_eq (p : ℕ × ℕ × ℕ) : encode p = encodeP 4 71 p := rfl

/-- The DIMACS header's variable count. -/
def encodeNumVars (p : ℕ × ℕ × ℕ) : ℕ := numVars (N p) (edgePairs p).length

end Encode

end H34
