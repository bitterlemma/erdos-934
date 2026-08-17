/-
Erdős problem #934 — the odd graph `O₄ = KG(7,3)` and the lower bound.

ATTRIBUTION.  The graph and the argument are **not ours**: H. Kumar, B. Mohar,
S. Pragada, "An improved bound for the strong clique index of graphs",
arXiv:2607.02698 (2 Jul 2026), Lemma 3.1.  Their proof is the one formalised
here, because it is the shortest and it is the one being cited.

KMP's argument, in one paragraph.  Vertices are the 3-subsets of `[7]`, adjacent
when disjoint.  For 3-sets `X, Y`: they are adjacent iff `X ∩ Y = ∅`, and at
distance `2` iff `|X ∩ Y| = 2` (a common neighbour is a 3-set avoiding `X ∪ Y`,
and `7 - |X ∪ Y| = |X ∩ Y| + 1` elements remain).  Now take edges `{A,A'}` and
`{B,B'}`.  Since `A, A'` are disjoint 3-sets, `A ∪ A'` omits exactly one element
of `[7]`, and likewise `B ∪ B'`; so `(A ∪ A') ∩ (B ∪ B')` has at least `5`
elements.  That intersection is partitioned by the four cross-intersections
`A∩B, A∩B', A'∩B, A'∩B'`, so by pigeonhole one of them has at least `2`
elements — whence those two vertices are at distance at most `2`, and the two
edges at `edgeEdist ≤ 2 < 3`.
-/
import H34.Edist

namespace H34

open Finset

/-- The vertex type of `O₄`: 3-subsets of `Fin 7`. -/
abbrev V4 : Type := {s : Finset (Fin 7) // s.card = 3}

namespace O4

theorem adj_iff {a b : V4} : OddGraph4.Adj a b ↔ Disjoint a.1 b.1 := Iff.rfl

/-- Adjacency in `O₄` is disjointness of `Finset`s, hence decidable — which is
what lets the two counting facts below fall to `decide` on a 35-vertex object,
as opposed to `Tight`, whose `edist` is an `sInf` and had to be reasoned. -/
instance instDecidableAdj : DecidableRel OddGraph4.Adj :=
  fun a b => inferInstanceAs (Decidable (Disjoint a.1 b.1))

/-- `O₄` is 4-regular: the neighbours of `a` are the 3-subsets of its
4-element complement, and `C(4,3) = 4`. -/
theorem degree_eq (a : V4) : (OddGraph4.neighborFinset a).card = 4 := by
  revert a; decide

theorem maxDeg : MaxDegLE OddGraph4 4 := by
  intro a
  have h : (OddGraph4.neighborSet a).ncard = OddGraph4.degree a := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      SimpleGraph.card_neighborSet_eq_degree]
  rw [h, ← SimpleGraph.card_neighborFinset_eq_degree, degree_eq]

/-- `O₄` has 70 edges: 35 vertices of degree 4. -/
theorem edgeCount_eq : edgeCount OddGraph4 = 70 := by
  have h : edgeCount OddGraph4 = OddGraph4.edgeFinset.card := by
    rw [edgeCount, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  rw [h]
  decide

/-- `|X ∪ Y| = 6 - |X ∩ Y|` for two 3-sets, in the form the counting needs. -/
theorem card_union (a b : V4) : (a.1 ∪ b.1).card + (a.1 ∩ b.1).card = 6 := by
  have h := Finset.card_union_add_card_inter a.1 b.1
  rw [a.2, b.2] at h
  omega

/-- Two 3-sets meeting in `3` points are equal. -/
theorem eq_of_card_inter_three {a b : V4} (h : 3 ≤ (a.1 ∩ b.1).card) : a = b := by
  have hsub : a.1 ∩ b.1 ⊆ a.1 := Finset.inter_subset_left
  have hae : a.1 ∩ b.1 = a.1 := Finset.eq_of_subset_of_card_le hsub (by rw [a.2]; omega)
  have hab : a.1 ⊆ b.1 := by
    rw [← hae]
    exact Finset.inter_subset_right
  exact Subtype.ext (Finset.eq_of_subset_of_card_le hab (by rw [a.2, b.2]))

/-- The distance-2 half of the dictionary: two 3-sets meeting in exactly `2`
points have a common neighbour, namely the complement of their union — which has
`7 - 4 = 3` elements, so it is a vertex. -/
theorem exists_common_neighbor {a b : V4} (h : (a.1 ∩ b.1).card = 2) :
    ∃ c : V4, OddGraph4.Adj a c ∧ OddGraph4.Adj b c := by
  have hu : (a.1 ∪ b.1).card = 4 := by have := card_union a b; omega
  have hc : ((a.1 ∪ b.1)ᶜ).card = 3 := by
    rw [Finset.card_compl, hu]
    simp
  refine ⟨⟨(a.1 ∪ b.1)ᶜ, hc⟩, ?_, ?_⟩
  -- `open Finset` would resolve a bare `disjoint_compl_right` into `Finset`,
  -- where it does not exist; the Boolean-algebra lemma is the root one.
  · exact Disjoint.mono_left Finset.subset_union_left _root_.disjoint_compl_right
  · exact Disjoint.mono_left Finset.subset_union_right _root_.disjoint_compl_right

/-- Two vertices meeting in at least `2` points are at `edist` at most `2`. -/
theorem edist_le_two {a b : V4} (h : 2 ≤ (a.1 ∩ b.1).card) :
    OddGraph4.edist a b ≤ ((2 : ℕ) : ℕ∞) := by
  rcases eq_or_lt_of_le h with h2 | h3
  · obtain ⟨c, hac, hbc⟩ := exists_common_neighbor h2.symm
    calc OddGraph4.edist a b ≤ OddGraph4.edist a c + OddGraph4.edist c b :=
          SimpleGraph.edist_triangle
      _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hac,
            SimpleGraph.edist_eq_one_iff_adj.mpr hbc.symm]
      _ = ((2 : ℕ) : ℕ∞) := by norm_num
  · have hab : a = b := eq_of_card_inter_three (by omega)
    subst hab
    simp

/-- Splitting a cross-intersection along a disjoint union. -/
theorem card_inter_union {A W₁ W₂ : Finset (Fin 7)} (h : Disjoint W₁ W₂) :
    (A ∩ (W₁ ∪ W₂)).card = (A ∩ W₁).card + (A ∩ W₂).card := by
  rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
  exact Finset.disjoint_of_subset_left Finset.inter_subset_right
    (Finset.disjoint_of_subset_right Finset.inter_subset_right h)

/-- KMP's pigeonhole: for two edges, one of the four cross-intersections has at
least `2` elements. -/
theorem exists_big_cross {a a' b b' : V4} (haa' : Disjoint a.1 a'.1)
    (hbb' : Disjoint b.1 b'.1) :
    2 ≤ (a.1 ∩ b.1).card ∨ 2 ≤ (a.1 ∩ b'.1).card ∨
    2 ≤ (a'.1 ∩ b.1).card ∨ 2 ≤ (a'.1 ∩ b'.1).card := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2, h3, h4⟩ := hcon
  -- `A ∪ A'` and `B ∪ B'` each have 6 of the 7 points, so they meet in ≥ 5
  have hU : (a.1 ∪ a'.1).card = 6 := by
    have := card_union a a'
    rw [Finset.disjoint_iff_inter_eq_empty.mp haa'] at this
    simpa using this
  have hW : (b.1 ∪ b'.1).card = 6 := by
    have := card_union b b'
    rw [Finset.disjoint_iff_inter_eq_empty.mp hbb'] at this
    simpa using this
  have hle : ((a.1 ∪ a'.1) ∪ (b.1 ∪ b'.1)).card ≤ 7 := by
    have := Finset.card_le_univ ((a.1 ∪ a'.1) ∪ (b.1 ∪ b'.1))
    simpa using this
  have hinter : 5 ≤ ((a.1 ∪ a'.1) ∩ (b.1 ∪ b'.1)).card := by
    have h := Finset.card_union_add_card_inter (a.1 ∪ a'.1) (b.1 ∪ b'.1)
    omega
  -- and it is partitioned by the four cross-intersections
  have hsplit : ((a.1 ∪ a'.1) ∩ (b.1 ∪ b'.1)).card
      = (a.1 ∩ (b.1 ∪ b'.1)).card + (a'.1 ∩ (b.1 ∪ b'.1)).card := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint]
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left haa')
  rw [card_inter_union (A := a.1) hbb', card_inter_union (A := a'.1) hbb'] at hsplit
  omega

/-- **KMP Lemma 3.1.** `O₄` is `3`-tight: every two of its edges are at distance
at most `2`. -/
theorem tight : Tight OddGraph4 3 := by
  intro e he f hf
  induction e using Sym2.ind with
  | _ a a' =>
  induction f using Sym2.ind with
  | _ b b' =>
  have haa' : Disjoint a.1 a'.1 := he
  have hbb' : Disjoint b.1 b'.1 := hf
  rw [edgeEdist_eq_min_four]
  have key : min (min (OddGraph4.edist a b) (OddGraph4.edist a b'))
      (min (OddGraph4.edist a' b) (OddGraph4.edist a' b')) ≤ ((2 : ℕ) : ℕ∞) := by
    rcases exists_big_cross haa' hbb' with h | h | h | h
    · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (edist_le_two h)
    · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (edist_le_two h)
    · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (edist_le_two h)
    · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (edist_le_two h)
  exact lt_of_le_of_lt key (by norm_num)

end O4

/-! ### Transport along a graph isomorphism

`Realised` quantifies over graphs on `Fin n`, but `O₄` is naturally a graph on a
subtype of `Finset (Fin 7)`.  Mathlib has no `edist`-invariance lemma for
`SimpleGraph.Iso`, so it is proved here.  Only the `≤` direction is needed —
every use is an upper bound — and it follows from mapping one walk.
-/

namespace Transport

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

theorem edist_le_of_iso (f : G ≃g G') (u v : V) :
    G'.edist (f u) (f v) ≤ G.edist u v := by
  by_cases h : G.edist u v = ⊤
  · rw [h]; exact le_top
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top h
    calc G'.edist (f u) (f v) ≤ ((p.map f.toHom).length : ℕ∞) := SimpleGraph.edist_le _
      _ = (p.length : ℕ∞) := by rw [SimpleGraph.Walk.length_map]
      _ = G.edist u v := hp

theorem vertEdist_le_of_iso (f : G ≃g G') (w a b : V) :
    vertEdist G' (f w) s(f a, f b) ≤ vertEdist G w s(a, b) := by
  rw [vertEdist_mk, vertEdist_mk]
  exact min_le_min (edist_le_of_iso f w a) (edist_le_of_iso f w b)

theorem edgeEdist_le_of_iso (f : G ≃g G') (a b c d : V) :
    edgeEdist G' s(f a, f b) s(f c, f d) ≤ edgeEdist G s(a, b) s(c, d) := by
  rw [edgeEdist_eq_min_four, edgeEdist_eq_min_four]
  exact min_le_min (min_le_min (edist_le_of_iso f a c) (edist_le_of_iso f a d))
    (min_le_min (edist_le_of_iso f b c) (edist_le_of_iso f b d))

theorem tight_of_iso (f : G ≃g G') {t : ℕ} (ht : Tight G t) : Tight G' t := by
  intro e' he' f' hf'
  induction e' using Sym2.ind with
  | _ x y =>
  induction f' using Sym2.ind with
  | _ z w =>
  -- pull the two edges back along `f`
  have hxy : G.Adj (f.symm x) (f.symm y) := by
    have := he'
    rw [SimpleGraph.mem_edgeSet] at this
    simpa using (f.symm.map_adj_iff).mpr this
  have hzw : G.Adj (f.symm z) (f.symm w) := by
    have := hf'
    rw [SimpleGraph.mem_edgeSet] at this
    simpa using (f.symm.map_adj_iff).mpr this
  have hbound := edgeEdist_le_of_iso f (f.symm x) (f.symm y) (f.symm z) (f.symm w)
  simp only [RelIso.apply_symm_apply] at hbound
  exact lt_of_le_of_lt hbound (ht _ hxy _ hzw)

theorem maxDegLE_of_iso (f : G ≃g G') {d : ℕ} (hd : MaxDegLE G d) : MaxDegLE G' d := by
  intro w
  have himg : G'.neighborSet w = f '' (G.neighborSet (f.symm w)) := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    constructor
    · intro hy
      refine ⟨f.symm y, ?_, by simp⟩
      simpa using (f.symm.map_adj_iff).mpr hy
    · rintro ⟨z, hz, rfl⟩
      have := (f.map_adj_iff).mpr hz
      simpa using this
  rw [himg, Set.ncard_image_of_injective _ f.injective]
  exact hd _

theorem edgeCount_of_iso (f : G ≃g G') : edgeCount G' = edgeCount G := by
  have himg : G'.edgeSet = (Sym2.map f) '' G.edgeSet := by
    ext e'
    induction e' using Sym2.ind with
    | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, Set.mem_image]
    constructor
    · intro hxy
      refine ⟨s(f.symm x, f.symm y), ?_, by simp⟩
      simpa using (f.symm.map_adj_iff).mpr hxy
    · rintro ⟨e, he, heq⟩
      induction e using Sym2.ind with
      | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      have hadj : G'.Adj (f a) (f b) := (f.map_adj_iff).mpr he
      have he2 : s(f a, f b) = s(x, y) := by simpa using heq
      rcases Sym2.eq_iff.mp he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
  rw [edgeCount, edgeCount, himg,
    Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)]

end Transport

end H34
