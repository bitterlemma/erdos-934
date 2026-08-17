# erdos-934 — `h₃(4) = 71`: the Lean development and the certified search

Artifacts for a contribution to
[Erdős problem #934](https://www.erdosproblems.com/934) by the Bitter Lemma
project (`bitterlemma@gmail.com` — monitored; questions and requests answered).
**The accompanying paper is forthcoming**; this repository is the machine-checkable
material on its own.

## The claim

For integers `d, t ≥ 1`, let `hₜ(d)` be the least `m` such that every graph of
maximum degree at most `d` with *at least* `m` edges contains two edges at
distance at least `t`; equivalently

```
hₜ(d) = 1 + max{ |E(G)| : Δ(G) ≤ d, every two edges of G are at distance ≤ t−1 }.
```

Call such a `G` *valid*. Cambie, Cames van Batenburg, de Joannis de Verclos and
Kang [CCJK] proved `h₃(3) = 23` and conjectured `h₃(Δ) ≤ Δ³ − Δ² + Δ + 2` with
equality when `Δ − 1` is a prime power. Kumar, Mohar and Pragada [KMP] refuted
the conjecture at `Δ = 4`, exhibiting the odd graph `O₄ = KG(7,3)` and deducing
`h₃(4) ≥ 71 > 54`.

This repository is the upper half: **no valid graph of maximum degree at most `4`
has `71` or more edges**, hence `h₃(4) = 71`. Consequently the projective-plane
construction underlying the conjecture, extremal at `Δ = 3`, is not extremal at
`Δ = 4`.

**The lower bound `h₃(4) ≥ 71` is not ours.** It is [KMP]'s, and their Lemma 3.1
— that `O₄` is 3-tight — is formalised here from their own pigeonhole argument
(`lean/H34/Odd.lean` carries the attribution in its header), not reproved.

> **[CCJK]** S. Cambie, W. Cames van Batenburg, R. de Joannis de Verclos and
> R. J. Kang, *Maximising line subgraphs of diameter at most t*, SIAM J. Discrete
> Math. **36** (2022), no. 2, 939–950. [arXiv:2103.11898](https://arxiv.org/abs/2103.11898)
>
> **[KMP]** H. Kumar, B. Mohar and S. Pragada, *An improved bound for the strong
> clique index of graphs*, preprint, 2026.
> [arXiv:2607.02698](https://arxiv.org/abs/2607.02698)

## Where the boundary falls

The argument has two halves and they are verified differently. The line between
them is the point of the arrangement below, so it is stated before anything else.

**Machine-checked in Lean 4** (`v4.33.0` with mathlib), with no `sorry`, and
`#print axioms` reporting exactly `[propext, Classical.choice, Quot.sound]` — in
particular no `native_decide` and no `bv_decide`:

1. **The finite reduction** — any valid graph collapses onto at most 80 vertices
   in four breadth-first layers from a base edge (`lean/H34/Reduction.lean`).
2. **The counting bound** `f(4) ≤ 79`, independent of every certificate, and its
   `d = 3` instance capping valid graphs of maximum degree `3` at 29 edges.
3. **Exhaustiveness of the case split** — every valid graph with at least 71
   edges has a layer profile in the explicit 123-element list
   `{6} × {16,17,18} × [28−n₂, 3n₂]`. The 123 cases are *proved* to cover
   everything, so nothing about the case analysis is assumed.
4. **The canonical relabelling** — the symmetry breaking the encoding uses is a
   theorem, not an argument (`lean/H34/Canonical.lean`).
5. **Completeness of the propositional encoding** — the encoding is a
   *definition* in the development (`H34.Encode.encode`), and every valid graph
   at a surviving profile induces a satisfying assignment of it
   (`lean/H34/Complete.lean`). This is the implication that makes
   unsatisfiability of a formula mean non-existence of a graph.
6. **The witness** `O₄`: 4-regular, 70 edges, 3-tight.
7. **The assembly** into `h₃(4) = 71`.

**Supplied from outside the proof assistant:** exactly the unsatisfiability of
123 explicit CNF formulas. The headline theorem displays it as a hypothesis
rather than hiding it in an axiom or a README:

```lean
theorem H34.Complete.h_three_four_of_encode
    (hcnf : ∀ p ∈ survivingProfiles, Cnf.Unsat (Encode.encode p)) : H34.h 3 4 = 71
```

That hypothesis is about **CNF formulas, not graphs**, and the difference is the
substance rather than the presentation. A graph-level hypothesis — which
`H34.h_three_four_of_cubes` still is, and it is kept in the development for
comparison — would silently carry item 5 along with the certificates; a reader of
such a statement sees no mention of the encoding and would reasonably take the
certificates to settle it. They do not. Item 5 settles it.

The hypothesis is discharged in three steps:

| step | what it establishes | what it trusts |
|---|---|---|
| kernel | `h₃(4) = 71` from `Cnf.Unsat (encode p)` for 123 profiles | the Lean kernel and three standard axioms |
| emission | each DIMACS file on disk re-parses to `encode p`, clause for clause, in order, 0 mismatches | Lean's **compiler** |
| search | 123 LRAT certificates refute exactly those files | `lrat-check`, a checker independent of the solver |

**The trust base is therefore: the Lean kernel for all of the mathematics, Lean's
compiler for the emission step, and `lrat-check` for the refutations.** This is
not a kernel-only proof and is not described as one.

Three limits on that sentence, since each is easy to overstate:

* The clause-for-clause audit removes the DIMACS *printer* from the trust base.
  It does not remove the *compiler*: the audit evaluates `encode p` with the same
  compiled Lean that wrote the file, so a miscompilation would make both sides
  wrong in the same way. Emission relocates a trust assumption rather than
  eliminating one — worth doing, because it trades a mathematical assumption
  whose failure would be silent for a syntactic one about a standard compiler.
* The audit's header check is a string equality against the variable count
  `encode` declares; no theorem here asserts that every literal lies in range.
  For these 123 files that is established by a second instrument: CaDiCaL rejects
  an out-of-range literal at parse time, and all 123 parsed and solved. The two
  checks cover the property jointly and neither covers it alone. Nothing in the
  main theorem depends on it — `encode p` is a mathematical object there, and no
  file, header or variable count is mentioned.
* An LRAT refutation certifies one specific clause list, so a certificate means
  something only together with the exact formula it refutes. Emission is
  byte-deterministic and SHA-256 manifests for both sides are in `manifests/`;
  the 123 certificate names were checked against the Lean profile list for set
  equality in both directions, so a case without a certificate — or a certificate
  without a case — is detected rather than tolerated.

## Not claimed

* **Anything about problem #934's own question.** #934 asks one to *estimate*
  `hₜ(d)`, and erdosproblems.com carries the banner "This is open, and cannot be
  resolved with a finite computation". Nothing here bears on that. This is one
  value of `hₜ` at one `(t,d)`, settled by a finite computation, and it leaves the
  problem exactly as open as it was.
* **Uniqueness of the extremal graph.** The theorem determines the maximum and
  says nothing about which graphs attain it — nor about which edge counts below
  `70` are realisable, which is open.
* **The lower bound.** `h₃(4) ≥ 71` is Kumar–Mohar–Pragada's.
* **An axiom-free proof.** The 123 refutations are checked outside the kernel.
  Why the kernel route does not reach this scale is measured, not assumed, in
  `kernel-mode/` below; `native_decide` would close the gap and is refused.
* **The converse of the encoding.** That every satisfying assignment decodes to a
  valid graph is *not* proved and is not needed — the argument runs only in the
  direction "valid graph ⇒ satisfying assignment", whose contrapositive is what
  an unsatisfiability result supplies. Its absence is deliberate.
* **The convention material.** The anchors pinning down the distance convention
  are settled by computation and by the published values. The one load-bearing
  piece of it, non-existence at exactly 19 edges for `(d,t) = (4,2)`, *is* proved
  (`lean/H34/NoNineteen.lean`).
* **Anything in `lean/H34/Targets.lean`.** That file holds statements this
  development does *not* prove — unconditional forms of the main result among
  them — deliberately left with `sorry` so they are visible rather than absent.
  Nothing above depends on any of it, which is what the axiom report certifies.

### One control that does not exist, and one that discriminates nothing

Since item 5 proves the encoding complete, empirical checks on the encoder are
regression tests rather than evidence. Two are worth stating anyway, because
their scope is easy to overstate and one of them is routinely banked as
reassurance when it is not.

`O₄` is edge-transitive with layer profile `(6,18,9)` from every edge, and at
that profile the formula with the edge floor set to `70` is **satisfiable** —
`n = 35`, 188,458 clauses — while at floor `71` it is unsatisfiable. Both halves
were re-run here:

```sh
cd lean
lake env lean --run emit.lean 70 6 18 9 /tmp/o4.cnf && cadical -q /tmp/o4.cnf
lake env lean --run emit.lean 71 6 18 9 /tmp/o5.cnf && cadical -q /tmp/o5.cnf
```

giving `s SATISFIABLE` (exit 10) and `s UNSATISFIABLE` (exit 20). The first is the
load-bearing half: an over-constrained encoding fails by *rejecting* a valid
graph, so satisfiability is the direction that could have caught the fault. The
original run went further and decoded the floor-70 model to a 35-vertex 4-regular
graph on 70 edges with `O₄`'s common-neighbour structure; that decoding was not
repeated here, only the satisfiability. The second half is implied by arithmetic
anyway, since the counting bound already gives `m ≤ 70` at `(6,18,9)`.

**But `(6,18,9)` is not one of the 123.** It is excluded correctly — its counting maximum is exactly 70,
below the threshold at which the case split is taken — and at `n₂ = 18` the
surviving profiles start at `n₃ = 10`. So the control shows the encoding admits a
valid graph and pins its value at 70 *there*, and shows nothing about any of the
123 formulas that carry the theorem.

No control of that kind is available inside the swept set, and the reason is
structural: it would need a valid graph at one of the 123 profiles, and no such
graph is known at any edge count. Lowering the edge floor does not produce one —
**all 123 formulas remain unsatisfiable with the floor removed entirely**, which
was re-run here (`emit.lean nocountall`, then CaDiCaL: 123/123 exit 20, 3m27s).
That reads like reassurance and is not. Unsatisfiability with the floor
removed is equally consistent with a correct encoding and with an
over-constrained one, and no outcome of that check could have told them apart. It
is recorded here so that it is not banked as evidence for something it does not
support.

## What is in the repository

```
lean/                    the Lean 4 development (this is the mathematics)
  lakefile.toml          project definition; mathlib pinned by lake-manifest.json
  lean-toolchain         leanprover/lean4:v4.33.0
  H34.lean               imports every module
  H34/Reduction.lean     the finite reduction, the counting bound, survivingProfiles
  H34/Canonical.lean     the canonical relabelling — the symmetry breaking, proved
  H34/Cnf.lean           CNF semantics and the sequential counter (Sinz 2005), proved
  H34/Vars.lean          the variable numbering and its injectivity (`code_inj`)
  H34/Encode.lean        `encode` — the encoding, as a definition
  H34/Complete.lean      completeness of the encoding; `h_three_four_of_encode`
  H34/Odd.lean           the odd graph O₄, 4-regular on 70 edges, 3-tight
  H34/NoNineteen.lean    ¬ Realised 4 2 19, the threshold convention's load-bearing fact
  H34/Statement.lean     the graph-level form `h_three_four_of_cubes`, and the witnesses
  H34/Targets.lean       what is NOT proved, stated with `sorry` so it is visible
  H34/{Defs,Edist,CnfAux,Rank,Relabel,Small,Support,Wlog,ProfilesThree}.lean
  emit.lean              DIMACS emission from `encode`, and the re-parse audit
regen.sh                 the LRAT regeneration: cadical over a directory of CNFs
lrat-check/              the checker: lrat-check.c from drat-trim, and its licence
manifests/
  SHA256-encode-cnf.txt  sha256 of the 123 emitted DIMACS files
  SHA256-encode-lrat.txt sha256 of the 123 LRAT certificates
  regen-timings.tsv      per-cube solve time and certificate size
  lrat-check-results.tsv per-cube verification verdict, exit status and time
kernel-mode/             the axiom-free route that does not reach this scale
independent/             the earlier, entirely separate PySAT pipeline (corroboration)
```

### The certificates are not in this repository

The manifests in `manifests/` describe **the certificates for the formulas
emitted by the Lean `encode` of this repository**, and nothing else. An earlier
sweep of ours used the Python encoder in `independent/` and produced files with
the *same names* and different contents; those are not these, and no manifest for
them is included here. If you are holding a file called
`cube_n1_6_n2_16_n3_12.cnf` from any other source, check its hash before
concluding anything.

The 123 DIMACS files are **1.7 GB** and their LRAT certificates are
**10.28 GiB**. Both regenerate byte-identically from what is here, which is
cheaper than transferring them — the whole sweep is well under half an hour on
one laptop, and the timings under "What has been checked" below are from a run
that started from nothing but this repository. `manifests/` carries the SHA-256
of every file on both sides, so a regenerated copy is checkable against the run
these results come from. Copies can be requested at the address above.

### `kernel-mode/`

Lean ships a formally verified LRAT checker and
[lrat-catcher](https://github.com/leansolving/lrat-catcher) composes a whole
cube-and-conquer run through it. Under `decide +kernel` that route is axiom-free
and it is the obvious way to remove `lrat-check` from the trust base. It does not
reach this problem's scale, for a reason worth recording because it is not the
expected one.

In kernel mode the certificate is embedded as a list of actions *and the formula
is embedded as a fully expanded term*, since the kernel cannot evaluate the
parser. Cost is therefore dominated by the **number of clauses in the base
formula**, not by the size of the certificate. Measured on synthetic instances
whose certificate is 16 bytes at every rung, so that only the formula varies: a
502-clause formula takes 29 seconds and 9 GB of memory, and a control with the
same clause count but 15 times fewer variables costs the same. The smallest of
the 123 formulas here has 179,793 clauses and the largest 1,079,369.

Subdividing the cubes does not help, and that is the decisive point: every child
of a split carries the *same* base formula, so refinement multiplies the dominant
cost rather than reducing it. The certificate — the only part splitting shrinks —
is not what binds. Extrapolating that one datapoint linearly in clause count puts
even the smallest of the 123 in the terabytes, which is not a number worth
refining.

It is worth being precise about *which* mode scales in what, because the two are
easy to swap and an earlier reading of ours did swap them. In **native** mode
cost is dominated by certificate size — peak memory fits `≈ 1.45 GB + 11.6 ×
(LRAT size)`, and elaboration *time* there tracks clause count. In **kernel**
mode it is clause count that dominates, for the reason above. Measuring a ladder
whose clause count and certificate size grow together cannot separate them, and
reading such a ladder as a statement about certificate size is the mistake; the
16-byte-certificate probe is what separates them.

This is worth separating from a superficially similar obstacle that turns out not
to exist. The certificates occupy 10.28 GiB, which invites the thought that they
are too large to check. They are not: `lrat-check` disposes of all 123 in about
two and a half minutes of CPU, because LRAT checking is near-linear in the
certificate.

`kernel-mode/` contains `kernel-lean433.patch` (lrat-catcher commit `4ec2168`
builds against Lean 4.30; the patch moves it to 4.33 — a toolchain bump plus two
`rfl`s where `simp only` stopped landing both sides in the same normal form), the
kernel-mode and native-mode probes on one real cube, and the `Scale_*` modules
used for the native-mode memory ladder. **The native-mode modules carry
`native_decide` axioms** and are here as measurement, not as evidence for the
theorem.

### `independent/`

An earlier, entirely separate pipeline written against PySAT. It selects the same
123 profiles and agrees on all 123 unsatisfiability results, with clause counts
within a few percent; at `d = 3, m ≥ 23` it reproves `h₃(3) = 23`, and at
`d = 3, m ≥ 22` it returns a satisfying assignment decoding to a 22-edge valid
graph.

**Agreement between two encoders is corroboration and no more** — both could be
over-constrained in the same way — and none of it is on the path of the theorem,
which runs through the Lean definition alone. It is here because the Lean sources
refer to it, and because omitting the instrument that agreed with you is how a
reader loses the ability to check whether the agreement meant anything.

Its `d = 3` control is the cheapest thing in this repository to run and the only
one that ends in a published value. It reproduces `h₃(3) = 23` *computationally*;
the Lean form of that value, `H34.Complete.h_three_three_of_encode`, is
conditional on its own 36 refutations exactly as the `d = 4` theorem is on 123:

```sh
cd independent && python3 cube_and_conquer_lrat.py --d 3 --m 23 --out /tmp/d3
```

```
=== done in 0.9s ===
  cubes: {'SAT': 0, 'UNSAT': 36, 'UNRESOLVED': 0}
  CONCLUSION: no configuration with >= 23 edges exists, so h_3(3) = 23.
```

## Checking it

Lean is fetched by `elan` from `lean-toolchain`; the first `lake build` downloads
and builds mathlib, which is the expensive part. A C compiler is needed for
`lrat-check`, and CaDiCaL 3.0.1 to regenerate certificates. `independent/` needs
Python 3 with PySAT; nothing else does.

### The Lean development

```sh
cd lean
lake exe cache get          # mathlib oleans, if available for your platform
lake build
```

The `cache get` line is mathlib's usual shortcut and is offered as such; the
build reported below was run against an already-populated `.lake`, so the
cold-start download is the one step in this README that has not been timed
here.

Then the axiom report, which is the check that matters:

```sh
cd lean
cat > /tmp/axioms.lean <<'EOF'
import H34
#print axioms H34.Complete.h_three_four_of_encode
#print axioms H34.Complete.cubesUnsat_of_encode
#print axioms H34.h_three_four_of_cubes
#print axioms H34.survivingProfiles_length
EOF
lake env lean /tmp/axioms.lean
```

`lake build` prints five `declaration uses 'sorry'` warnings and they are all in
`H34/Targets.lean`, which is what that file is for. If a `sorry` ever leaked into
the chain, the axiom report would show `sorryAx`; it does not.

### The formulas and the certificates

```sh
REPO=$PWD
cc -std=c99 -DLONGTYPE -O2 -o "$REPO/lrat-check/lrat-check" "$REPO/lrat-check/lrat-check.c"

cd "$REPO/lean"
lake env lean --run emit.lean all      /tmp/cnf     # 123 files, 1.7 GB
lake env lean --run emit.lean checkall /tmp/cnf     # re-parse audit vs `encode p`
(cd /tmp/cnf && shasum -a 256 -c "$REPO/manifests/SHA256-encode-cnf.txt")

cd "$REPO"
./regen.sh /tmp/cnf /tmp/out                        # cadical --lrat --no-binary --no-factor
(cd /tmp/out/proofs && shasum -a 256 -c "$REPO/manifests/SHA256-encode-lrat.txt")

for f in /tmp/cnf/*.cnf; do
  b=$(basename "$f" .cnf)
  "$REPO/lrat-check/lrat-check" "$f" "/tmp/out/proofs/$b.lrat"
done
```

`regen.sh` takes `<cnf-dir> <out-dir> [jobs] [max-load]` and refuses to report
success unless every cube came back UNSAT. It looks for `cadical` on `$PATH`;
set `CADICAL=/path/to/cadical` if it is elsewhere.

One cube, if the sweep is more than you want to run — this is the whole chain end
to end in about a minute, and it is the cheapest thing that could have failed:

```sh
REPO=$PWD
cd "$REPO/lean"
lake env lean --run emit.lean one   6 16 33 /tmp/c.cnf
lake env lean --run emit.lean check 6 16 33 /tmp/c.cnf
cadical -q --lrat --no-binary --no-factor /tmp/c.cnf /tmp/c.lrat
"$REPO/lrat-check/lrat-check" /tmp/c.cnf /tmp/c.lrat
shasum -a 256 /tmp/c.cnf /tmp/c.lrat   # compare against manifests/
```

which prints, in order, `OK 6 16 33: 459492 clauses, header and all clauses
match`, `s UNSATISFIABLE`, `c VERIFIED`, and two hashes that appear verbatim in
`manifests/`.

CaDiCaL's own proof checking is enabled by default and is **not** counted
anywhere here. That is the program that produced the proofs checking them, which
is not independent verification and is not reported as such.

## What has been checked

Every command below was run against *this* repository, in this state, before it
was deposited — not against the working copy it was exported from. Apple M3 Pro,
36 GB, four cubes at a time under `nice`, CaDiCaL 3.0.1, Lean v4.33.0. Times are
wall-clock on a machine that was doing other work, so read them as an order of
magnitude rather than as a benchmark.

| check | outcome |
|---|---|
| `lake build` | `Build completed successfully (8726 jobs)`, 4m00s, warnings only |
| `sorry` warnings | 5, all in `H34/Targets.lean`, none reachable from the theorem |
| `#print axioms H34.Complete.h_three_four_of_encode` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms H34.Complete.cubesUnsat_of_encode` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms H34.h_three_four_of_cubes` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms H34.survivingProfiles_length` | `does not depend on any axioms` |
| `emit.lean all` | 123 files, 1.7 GB, one process, 6m12s |
| `emit.lean checkall` | `checked 123 cubes; 0 mismatched`, 9m07s |
| `shasum -a 256 -c manifests/SHA256-encode-cnf.txt` | 123 OK, 0 failed |
| `regen.sh` | `cubes: 123   rc=20 (UNSAT): 123   certificates: 10.28 GiB   slowest: 184s (manifest per-cube times are from the original sweep; re-runs vary with load)`, 6m12s wall |
| `shasum -a 256 -c manifests/SHA256-encode-lrat.txt` | 123 OK, 0 failed |
| `lrat-check` on all 123 | **123 VERIFIED**, every exit status 0, 149s CPU, slowest 19s |
| one cube (6,16,33) end to end | `OK 6 16 33: 459492 clauses, header and all clauses match`, `s UNSATISFIABLE`, `c VERIFIED`, both hashes in `manifests/` |
| `independent/`, `d = 3` control | 36/36 UNSAT, `h_3(3) = 23`, 0.9s |
| profile list vs manifests | set-equal both ways (0 in Lean without a file, 0 files not in Lean); CNF and LRAT name sets identical; all 246 hashes distinct |
| `O₄` control at `(6,18,9)` | floor 70 `s SATISFIABLE` (exit 10), floor 71 `s UNSATISFIABLE` (exit 20) |
| floor removed, all 123 (`nocountall`) | 123/123 exit 20 (UNSAT), 3m27s — the check that discriminates nothing, run anyway |

The two hash checks are the load-bearing ones and are worth reading twice: the
formulas *and the certificates* came back byte-identical to the manifests, from a
sweep that shared nothing with the original run but the sources in this
repository. Emission is deterministic and so is CaDiCaL given the same input and
flags, but "should be deterministic" and "was" are different claims, and only the
second one is in the table. The solve was in fact run twice, and the second run
reproduced all 123 certificates to the byte as well.

One figure the table does not carry: the smallest formula has 179,793 clauses and
the largest 1,079,369, measured from the emitted headers rather than quoted.

## Provenance

Produced with Claude (Anthropic) under human direction and review, as part of a
verification-gated campaign on the Erdős problems. The design decision the whole
arrangement rests on is worth naming, because the obvious alternative is
unworkable: the instinct is to treat the formula an existing generator produces as
ground truth and prove a Lean encoding *equal* to it, but that is an equality
between objects of 179,793 to 1,079,369 clauses — exactly the regime the kernel
cannot reach. Reversing the direction of trust removes the obligation entirely.
The completeness proof never reifies the clause list; membership in the encoding
unfolds to existential statements over index ranges and each family is discharged
with symbolic indices, so the kernel never constructs the large object. One
therefore defines the encoding in Lean, proves completeness against *it*, emits
the files from that definition, and refutes the emitted files — leaving "are the
emitted files the definition?" as an auditable syntactic question rather than a
mathematical one.

`lrat-check` is Marijn Heule's, from
[drat-trim](https://github.com/marijnheule/drat-trim) (commit `2e3b2dc`),
redistributed here under its own MIT licence in `lrat-check/LICENSE`. Everything
else is MIT licensed. © 2026 The Bitter Lemma project.
