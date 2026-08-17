/-
Erdős problem #934 — the statements to be proved.

ATTRIBUTION.  `kmp_lower` (h 3 4 ≥ 71, via the odd graph O₄) is due to
H. Kumar, B. Mohar and S. Pragada, "An improved bound for the strong clique
index of graphs", arXiv:2607.02698 (2 Jul 2026), Lemma 3.1.  It is restated here
because the formalisation needs it, not because it is ours.  Everything in the
`upper` direction is this project's contribution.
-/
import H34.Reduction
import H34.Odd
import H34.Small
import H34.NoNineteen
import H34.ProfilesThree

namespace H34

open scoped Classical

/-! ### The witness (Kumar–Mohar–Pragada) -/

theorem O4_maxDeg : MaxDegLE OddGraph4 4 := O4.maxDeg

/-- KMP Lemma 3.1.  Their proof: for edges `{A,A'}` and `{B,B'}`, the sets
`A ∪ A'` and `B ∪ B'` each omit exactly one element of `[7]`, so their
intersection has size `≥ 5`; it is partitioned by the four cross-intersections,
so one has size `≥ 2`, and a 2-element intersection leaves a 3-set outside the
union to serve as a common neighbour. -/
theorem O4_tight : Tight OddGraph4 3 := O4.tight

theorem O4_edgeCount : edgeCount OddGraph4 = 70 := O4.edgeCount_eq

/-! ### The two halves -/

/-! ### The externally certified input, as an explicit hypothesis

This follows `zeta-23-lean`'s `EnclOK` pattern, and the point of the pattern is
disclosure: the step this development cannot currently supply in Lean is a
**hypothesis displayed in the statement** of every theorem that uses it — not an
axiom, not a `native_decide`, and not a caveat in a README that a reader of the
theorem would never see.

What is external, stated precisely, because there are *two* gaps and only one of
them is the certificates:

1. the 123 LRAT refutations themselves (independently re-checked: `lrat-check`
   on all 123.  Lean's own verified LRAT checker also composes the `d = 3`
   control, but only in *native* mode, so that run carries `native_decide`
   axioms and is measurement rather than part of this chain), and
2. the **encoder**: that a valid graph of profile `p` really does yield a
   satisfying assignment of `cube p`'s CNF.

`CubeUnsat` is therefore stated at the level of *graphs*, not of CNFs. Stating it
about CNFs would quietly hide (2) — the reader would have to know whether the
encoder is verified to see the gap.

**Gap (2) is now closed**, which is why this theorem is no longer the headline
one. `H34.Complete.cubesUnsat_of_encode` proves the encoding complete, so
`H34.Complete.h_three_four_of_encode` carries a hypothesis about the 123 *CNF
formulas* instead, and that is the statement the certificates actually meet. What
follows is kept because it is the weaker, graph-level form and because
`h_three_four_of_encode` is proved from it. -/

/-- `CubeUnsat p` — what one cube of the sweep buys: no graph of maximum degree
at most `4` in which every two edges are at distance at most `2` has layer
profile `p` from one of its own edges and more than `70` edges.

For `p = (6, n₂, n₃)` the external evidence is
`cube_n1_6_n2_<n₂>_n3_<n₃>.lrat` checked against
`cube_n1_6_n2_<n₂>_n3_<n₃>.cnf`; the repository README carries the sha256
manifests and the re-checking commands. -/
def CubeUnsat (p : ℕ × ℕ × ℕ) : Prop :=
  ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V) (e : Sym2 V),
    MaxDegLE G 4 → Tight G 3 → e ∈ G.edgeSet → layerProfile G e = p →
    edgeCount G ≤ 70

/-- The whole external input: one conjunct per surviving profile.  Because
`survivingProfiles` is *proved* exhaustive (`H34.profile_mem_surviving'`), this
is exactly 123 named obligations and no more — the case analysis itself is not
being assumed. -/
def CubesUnsat : Prop := ∀ p ∈ survivingProfiles, CubeUnsat p

/-- The upper bound, conditional on the sweep.  Note the shape: the reduction,
the counting bound and the 123-way case split are all *proved* here; the
hypothesis supplies only the 123 leaves. -/
theorem upper_of_cubes (hcubes : CubesUnsat) {V : Type} [inst : Finite V]
    (G : SimpleGraph V) (hd : MaxDegLE G 4) (ht : Tight G 3) :
    edgeCount G ≤ 70 := by
  by_contra hgt
  have h71 : 71 ≤ edgeCount G := by omega
  obtain ⟨e, he⟩ : ∃ e, e ∈ G.edgeSet := by
    by_contra hE
    push_neg at hE
    have hempty : G.edgeSet = ∅ := by
      ext f
      simp only [Set.mem_empty_iff_false, iff_false]
      exact hE f
    rw [edgeCount, hempty] at h71
    simp at h71
  have hmem := profile_mem_surviving' hd ht he h71
  have hle := hcubes _ hmem V inst G e hd ht he rfl
  omega

theorem maxEdges_le_of_cubes (hcubes : CubesUnsat) : maxEdges 4 3 ≤ 70 := by
  refine csSup_le' ?_
  rintro m ⟨n, G, hdeg, ht, rfl⟩
  exact upper_of_cubes hcubes G hdeg ht

/-- The matching lower bound.  **NOT OURS** — Kumar–Mohar–Pragada
2026, Lemma 3.1, via the odd graph `O₄`.  Unlike the upper bound this needs no
external input at all: it is a single explicit 35-vertex graph. -/
theorem maxEdges_ge_seventy : 70 ≤ maxEdges 4 3 := by
  classical
  have hcard : Fintype.card V4 = 35 := by decide
  obtain ⟨f⟩ : Nonempty (V4 ≃ Fin 35) := ⟨Fintype.equivFinOfCardEq hcard⟩
  have iso := SimpleGraph.Iso.map f OddGraph4
  show 70 ≤ sSup {m | Realised 4 3 m}
  refine le_csSup bddAbove_realised ⟨35, _, Transport.maxDegLE_of_iso iso O4.maxDeg,
    Transport.tight_of_iso iso O4.tight, ?_⟩
  rw [Transport.edgeCount_of_iso iso]
  exact O4.edgeCount_eq

/-- Lower bound.  NOT OURS — Kumar–Mohar–Pragada 2026, Lemma 3.1.  Stated after
`maxEdges_ge_seventy`, which is where the content is. -/
theorem kmp_lower : 71 ≤ h 3 4 := by
  have := maxEdges_ge_seventy
  rw [h]
  omega

/-! ### Main theorem -/

/-- **`h₃(4) = 71`, conditional on the 123 cube refutations.**

This is the honest headline: everything except the 123 leaves is machine-checked
Lean, and the leaves are named, externally re-checkable certificates carried as
a visible hypothesis rather than assumed. -/
theorem h_three_four_of_cubes (hcubes : CubesUnsat) : h 3 4 = 71 := by
  have hub := maxEdges_le_of_cubes hcubes
  have hlb := maxEdges_ge_seventy
  rw [h]
  omega

/-- The convention-free conditional form: mentions neither the threshold
convention nor `sSup`. -/
theorem main_convention_free_of_cubes (hcubes : CubesUnsat) :
    (∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
        MaxDegLE G 4 → Tight G 3 → edgeCount G ≤ 70)
    ∧ (∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
        MaxDegLE G 4 ∧ Tight G 3 ∧ edgeCount G = 70) := by
  -- the witness needs no transport: `V4` is already a `Type`
  exact ⟨fun V _ G hd ht => upper_of_cubes hcubes G hd ht,
    ⟨V4, inferInstance, OddGraph4, O4.maxDeg, O4.tight, O4.edgeCount_eq⟩⟩

/-! ### Controls

These are the formal analogue of the paper's numerical controls: a
formalisation that cannot reprove the published values is not to be trusted.
The two published values that need their own search and certificate pipeline —
`h 3 3 = 23` and `h 2 4 = 21` — are stated, unproved, in `H34/Targets.lean`.
-/

/-- `h 3 2 = 8`, from the counting bound alone with no search.

The doc comment this replaces claimed exactly that, and the claim holds for the
upper half: `Small.realised_le_seven` is the degree-sum bound
(`Reduction.two_mul_edgeCount_le`) together with the two layer bounds
`card_layer1'` and `card_layer_succ'` at `d = 2`, and no search.  The lower half
is not counting, though — it needs a witness, and `C₇` is it
(`Small.realised_seven`). -/
theorem h_three_two : h 3 2 = 8 := by
  have hub : maxEdges 2 3 ≤ 7 := csSup_le' fun _ hm => Small.realised_le_seven hm
  have hlb : 7 ≤ maxEdges 2 3 := by
    show 7 ≤ sSup {m | Realised 2 3 m}
    exact le_csSup Small.bddAbove_realised_two_three Small.realised_seven
  rw [h]
  omega

/-- **The lower half of the published `h₃(3) = 23`**, machine-checked.

Cambie–Cames van Batenburg–de Joannis de Verclos–Kang's value needs a `22`-edge
graph of maximum degree `3` with all edge pairs at distance at most `2`;
`Small.G22` is one, on `15` vertices.  The matching upper half — `maxEdges 3 3 ≤ 22`
— needs the `d = 3` sweep, so `Targets.h_three_three` remains a target; what is no
longer assumed is that a witness exists.

The `d = 3` case split the sweep would run over is proved:
`H34.profile_mem_survivingThree'`, 36 profiles. -/
theorem twentythree_le_h_three_three : 23 ≤ h 3 3 := by
  have hlb : 22 ≤ maxEdges 3 3 := by
    show 22 ≤ sSup {m | Realised 3 3 m}
    exact le_csSup Small.bddAbove_realised_three_three Small.realised_twentytwo
  rw [h]
  omega

/-- `h 3 3 ≤ 30` with no search at all, the `d = 3` analogue of `upper_eighty`. -/
theorem h_three_three_le_thirty : h 3 3 ≤ 30 := by
  have hub : maxEdges 3 3 ≤ 29 := csSup_le' fun _ hm => Small.realised_le_twentynine hm
  rw [h]
  omega

/-! ### The `d = 3` control, conditional on its own sweep

The same shape as `CubesUnsat`, one degree down: `36` named obligations instead
of `123`, and the case analysis is again *proved* exhaustive
(`profile_mem_survivingThree'`) rather than assumed. -/

/-- `CubeUnsatThree p` — no graph of maximum degree at most `3` in which every two
edges are at distance at most `2` has layer profile `p` from one of its own edges
and more than `22` edges. -/
def CubeUnsatThree (p : ℕ × ℕ × ℕ) : Prop :=
  ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V) (e : Sym2 V),
    MaxDegLE G 3 → Tight G 3 → e ∈ G.edgeSet → layerProfile G e = p →
    edgeCount G ≤ 22

/-- One conjunct per surviving `d = 3` profile — exactly 36. -/
def CubesUnsatThree : Prop := ∀ p ∈ survivingProfilesThree, CubeUnsatThree p

theorem upper_of_cubes_three (hcubes : CubesUnsatThree) {V : Type} [inst : Finite V]
    (G : SimpleGraph V) (hd : MaxDegLE G 3) (ht : Tight G 3) :
    edgeCount G ≤ 22 := by
  by_contra hgt
  have h23 : 23 ≤ edgeCount G := by omega
  obtain ⟨e, he⟩ : ∃ e, e ∈ G.edgeSet := by
    by_contra hE
    push_neg at hE
    have hempty : G.edgeSet = ∅ := by
      ext f
      simp only [Set.mem_empty_iff_false, iff_false]
      exact hE f
    rw [edgeCount, hempty] at h23
    simp at h23
  have hmem := profile_mem_survivingThree' hd ht he h23
  have hle := hcubes _ hmem V inst G e hd ht he rfl
  omega

theorem maxEdges_le_of_cubes_three (hcubes : CubesUnsatThree) : maxEdges 3 3 ≤ 22 := by
  refine csSup_le' ?_
  rintro m ⟨n, G, hdeg, ht, rfl⟩
  exact upper_of_cubes_three hcubes G hdeg ht

/-- **`h₃(3) = 23`, conditional on the 36 cube refutations.**  The lower half is
unconditional (`twentythree_le_h_three_three`); only `maxEdges 3 3 ≤ 22` is
bought by the sweep. -/
theorem h_three_three_of_cubes (hcubes : CubesUnsatThree) : h 3 3 = 23 := by
  have hub := maxEdges_le_of_cubes_three hcubes
  have hlb := twentythree_le_h_three_three
  rw [h] at hlb ⊢
  omega

/-! ### The threshold convention is not the literal one

The reason the accompanying paper spends a section on conventions:
no graph of maximum degree `≤ 4` has exactly `19` edges with all edge pairs at
distance `≤ 1`, although such graphs exist with exactly `18` and `20`.  So the
literal reading would make `h 2 4 = 19`, contradicting the published `21`.

All three facts are proved.  The two witnesses are `H34/Small.lean`; the
non-existence at `19` was originally a SAT result and is now a theorem,
`H34/NoNineteen.lean`.  Nothing here is conditional on anything external.
-/

theorem realised_eighteen : Realised 4 2 18 := Small.realised_eighteen

theorem realised_twenty : Realised 4 2 20 := Small.realised_twenty

/-- **Proved.**  No graph of maximum degree at most `4` has
exactly `19` edges with every two edges at distance at most `1`.

The realisable set therefore has a hole at `19` — compare `realised_eighteen` and
`realised_twenty` — which is exactly what makes the literal reading of `h t d`
disagree with the threshold reading.  Proof: `H34/NoNineteen.lean`. -/
theorem no_nineteen : ¬ Realised 4 2 19 := by
  rintro ⟨n, G, hdeg, ht, hcount⟩
  classical
  exact NoNineteen.not_valid G hdeg ht hcount

/-- **The two readings differ, given the `m = 19` refutation.**

Kept because it isolates the one fact the argument turns on, and because the
`19`-edge non-existence was external when this was written.  `no_nineteen`
discharges it; see `threshold_ne_literal` below.  Note that the *other* half —
`h 2 4 ≥ 21`, i.e. the `20`-edge witness — is proved here rather than taken from
the literature, so the published `h 2 4 = 21` is not needed either. -/
theorem threshold_ne_literal_of_no_nineteen (h19 : ¬ Realised 4 2 19) :
    hLiteral 2 4 ≠ h 2 4 := by
  have hlit : hLiteral 2 4 ≤ 19 := Nat.sInf_le h19
  have h20 : 20 ≤ maxEdges 4 2 := by
    show 20 ≤ sSup {m | Realised 4 2 m}
    exact le_csSup Small.bddAbove_realised_four_two Small.realised_twenty
  rw [h]
  omega

/-- **The threshold convention is not the literal one**, unconditionally.

`hLiteral 2 4 ≤ 19 < 21 ≤ h 2 4`: the left because `19` edges are not realisable,
the right because `C₅[K̄₂]` realises `20`.  So the choice made in `H34.Defs` is a
real choice, and it is the one the literature makes — under the literal reading
the published `h 2 4 = 21` would be false. -/
theorem threshold_ne_literal : hLiteral 2 4 ≠ h 2 4 :=
  threshold_ne_literal_of_no_nineteen no_nineteen

/-! ### Bridge lemma

`Realised` is stated over `Fin n`; the mathematics is about arbitrary finite
graphs.  Transport along an equivalence.
-/

/-- **The bridge.**  Any finite graph is `Realised` at its own edge count: pick
an equivalence `V ≃ Fin n`, push the graph along it, and transport the three
properties with the `Transport` lemmas of `H34/Odd.lean`. -/
theorem realised_of_finite {V : Type} [Finite V] (G : SimpleGraph V) (d t : ℕ)
    (hd : MaxDegLE G d) (ht : Tight G t) : Realised d t (edgeCount G) := by
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin V
  have iso := SimpleGraph.Iso.map f G
  exact ⟨n, _, Transport.maxDegLE_of_iso iso hd, Transport.tight_of_iso iso ht,
    Transport.edgeCount_of_iso iso⟩

end H34
