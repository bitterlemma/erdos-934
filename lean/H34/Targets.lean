/-
Erdős problem #934 — TARGETS.  **NOTHING IN THIS FILE IS PROVED.**

Every declaration below ends in `sorry`.  They are statements this development
would like to have and does not have, kept in the repository so that the gap is
visible rather than absent.  `lake build` prints a `declaration uses 'sorry'`
warning for each one; that warning is the point of the file and must not be
suppressed.  The only module that imports this one is the root aggregator
`H34.lean` — which is what gets it built and checked — so no result anywhere in
the development can depend on any of it.  Verify with `#print axioms`: `sorryAx`
for everything here, `[propext, Classical.choice, Quot.sound]` for the real
theorems.

WHAT THE ACTUAL RESULT IS.  `H34.Complete.h_three_four_of_encode`, in
`H34/Complete.lean`:

    theorem h_three_four_of_encode
        (hcnf : ∀ p ∈ survivingProfiles, Cnf.Unsat (Encode.encode p)) : h 3 4 = 71

`h 3 4 = 71`, conditional on the unsatisfiability of `123` explicit CNF formulas
that this development itself defines.  It is sorry-free on exactly
`[propext, Classical.choice, Quot.sound]`, and the `123` refutations are the
LRAT certificates listed in the repository README, independently re-checked.  The
weaker `H34.h_three_four_of_cubes` carries a graph-level hypothesis instead.

TWO CLASSES OF GAP, and they are different in kind.

(A) UNCONDITIONAL FORMS — `upper`, `h_three_four`, `main_convention_free`.
    Each is a conditional theorem that already exists, with its hypothesis
    discharged *inside the Lean kernel*.  That is not an engineering backlog
    item: the kernel-mode LRAT checker was measured at ~9 GB for a
    500-clause formula with a 16-byte certificate, against formulas of ~10⁶
    clauses here, and the cost is in the kernel's term representation rather
    than in anything we control.  `native_decide` would close them and is
    refused: it is outside the trust base this project claims.

(B) ONE PUBLISHED CONTROL VALUE, AND ONE THAT IS NOW ONLY KERNEL-BOUND.
    `h_two_four` is genuinely not attempted: at `t = 2` the layout the encoder is
    built on does not apply, and the target is CGTT's theorem rather than a sweep.
    `h_three_three` has *changed class*: its sweep has been run through this
    development's encoder (36 cubes, audited, refuted, checked), so it now sits
    exactly where `h_three_four` sits — conditional theorem proved, certificates
    checked outside the kernel.  See its doc comment.

(C) NOTHING.  There used to be a third class here — the `m = 19`
    non-existence, `no_nineteen`, and `threshold_ne_literal` which depends on it.
    Both are now proved: `H34.no_nineteen` and `H34.threshold_ne_literal` in
    `H34/Statement.lean`, from the development in `H34/NoNineteen.lean`.
    They are named here only so that a
    reader who comes looking for them in the targets file finds out where they
    went.

So this file holds five statements, not seven, and both of the remaining classes
are blocked on running something rather than on proving something.
-/
import H34.Statement

namespace H34

namespace Targets

open scoped Classical

/-! ### (A) The unconditional forms -/

/-- Upper bound, the contribution of this project.  Every graph of maximum
degree at most `4` in which all edge pairs are at distance at most `2` has at
most `70` edges.  Stated for an arbitrary finite vertex type so that it does not
depend on the `Fin n` modelling choice in `Realised`.

**Target, not a theorem.**  The proved form is `H34.upper_of_cubes`, and
`H34.Complete.cubesUnsat_of_encode` reduces its hypothesis to the `123`
refutations. -/
theorem upper {V : Type*} [Finite V] (G : SimpleGraph V)
    (hd : MaxDegLE G 4) (ht : Tight G 3) : edgeCount G ≤ 70 := by
  sorry

/-- The unconditional statement.  **Still a target, not a theorem** — it is
`h_three_four_of_cubes` with `CubesUnsat` discharged inside Lean, which needs a
verified encoder and a checker that reaches our scale.  Class (A) above records
why the kernel-mode route to that does not exist today.

(The encoder half is no longer missing: `H34.Complete` discharges it, which is
why `H34.Complete.h_three_four_of_encode` needs only the `123` CNF refutations.
What remains is checking those refutations in the kernel.) -/
theorem h_three_four : h 3 4 = 71 := by
  sorry

/-- The same statement in the convention-free form recommended in §2.2 of the
paper: it mentions neither the threshold convention nor `sSup`.

**Target, not a theorem.**  The proved form is
`H34.main_convention_free_of_cubes`. -/
theorem main_convention_free :
    (∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
        MaxDegLE G 4 → Tight G 3 → edgeCount G ≤ 70)
    ∧ (∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
        MaxDegLE G 4 ∧ Tight G 3 ∧ edgeCount G = 70) := by
  sorry

/-! ### (B) The published control values

The formal analogue of the paper's numerical controls.  Both are
published, both are cited in the paper, and both would be reproducible by the
same method as the main result at a smaller scale: a layer-profile case split
followed by a SAT sweep with certificates.  Neither pipeline has been run, so
neither is claimed.  `h 3 2 = 8` — the one control that needs no search — *is*
proved, in `H34/Statement.lean`. -/

/-- Cambie–Cames van Batenburg–de Joannis de Verclos–Kang, `h₃(3) = 23`.

**This is no longer waiting on anything external.**  The
sweep has been run through this development's own encoder and the control is now
at parity with the main theorem:

* `H34.twentythree_le_h_three_three : 23 ≤ h 3 3` — unconditional, from the
  `22`-edge witness `Small.G22`;
* `H34.Complete.h_three_three_of_encode` — `h 3 3 = 23` given the `36`
  refutations of `Encode.encodeP 3 23`, axiom-clean;
* the `36` certificates, checked by `lrat-check`, with the emission audited at
  0 mismatches.

So this declaration is a target for exactly the reason `h_three_four` is: the
refutations are checked outside Lean, and every one of the `36` `d = 3` cubes
was measured as past the point where kernel mode finishes.  It is *not* a
target for want of a pipeline, and it is not a value we are citing rather than
reproducing. -/
theorem h_three_three : h 3 3 = 23 := by
  sorry

/-- Chung–Gyárfás–Tuza–Trotter, `h₂(4) = 21`.  Also the load-bearing fact behind
the threshold convention: see `threshold_ne_literal`.

**Target, not a theorem.**  Published value, cited in the paper; reproducible by
this project's method at `t = 2`, deliberately not done in Lean.  Note that the
`≥ 21` half *is* proved — `H34.realised_twenty` exhibits `C₅[K̄₂]` — so only
`maxEdges 4 2 ≤ 20` is missing. -/
theorem h_two_four : h 2 4 = 21 := by
  sorry

end Targets

end H34
