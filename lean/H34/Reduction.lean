/-
Erdős problem #934 — the finite-reduction lemma and the counting bound.

References are to the accompanying paper.

Structure of this file.  Each part of the reduction is proved twice: once in a
primed form whose hypotheses are the individual components of `Config` (and, for
the parts that need a vertex to be non-isolated, non-isolation of *that* vertex
only), and once in the planned `Config` form, which is a one-line wrapper.  The
primed forms are what the counting bound needs: the extremal problem does not
exclude isolated vertices, so `Config.noIsolated` is not available there.
-/
import H34.Defs
import H34.Edist

namespace H34

open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ} {e : Sym2 V}

/-- Hypothesis bundle used throughout: `G` has no isolated vertices, maximum
degree at most `d`, is `3`-tight, and `e` is one of its edges. -/
structure Config (G : SimpleGraph V) (d : ℕ) (e : Sym2 V) : Prop where
  noIsolated : ∀ v : V, ∃ w, G.Adj v w
  maxDeg : MaxDegLE G d
  tight : Tight G 3
  mem : e ∈ G.edgeSet

/-! ### Layer membership, unfolded -/

omit [Finite V] in
theorem mem_layer_iff {w : V} {k : ℕ} : w ∈ layer G e k ↔ vertEdist G w e = (k : ℕ∞) :=
  Iff.rfl

omit [Finite V] in
/-- Layers are pairwise disjoint: a vertex has exactly one layer index. -/
theorem layer_index_unique {w : V} {i j : ℕ} (hi : w ∈ layer G e i) (hj : w ∈ layer G e j) :
    i = j := by
  have : (i : ℕ∞) = (j : ℕ∞) := (mem_layer_iff.mp hi).symm.trans (mem_layer_iff.mp hj)
  exact_mod_cast this

/-! ### Two one-line consequences of the hypotheses, used everywhere -/

omit [Finite V] in
/-- Tightness, applied to the base edge `e` and an arbitrary edge `xy`. -/
theorem tight_min' (ht : Tight G 3) (he : e ∈ G.edgeSet) {x y : V} (hxy : G.Adj x y) :
    min (vertEdist G x e) (vertEdist G y e) < ((3 : ℕ) : ℕ∞) := by
  have h := ht e he s(x, y) hxy
  rwa [edgeEdist_mk_right] at h

omit [Finite V] in
theorem tight_min (hC : Config G d e) {x y : V} (hxy : G.Adj x y) :
    min (vertEdist G x e) (vertEdist G y e) < ((3 : ℕ) : ℕ∞) :=
  tight_min' hC.tight hC.mem hxy

omit [Finite V] in
/-- Adjacent vertices are at `vertEdist` differing by at most one. -/
theorem vertEdist_step {x y : V} (hxy : G.Adj x y) (e : Sym2 V) :
    vertEdist G x e ≤ vertEdist G y e + 1 := by
  have h := vertEdist_le_vertEdist_add (G := G) x y e
  rwa [SimpleGraph.edist_eq_one_iff_adj.mpr hxy] at h

/-! ### The finite-reduction lemma, parts (a)–(e) of the paper -/

omit [Finite V] in
/-- The quantitative form of (a): every *non-isolated* vertex is at `vertEdist`
at most `3` from the base edge.  An edge both of whose endpoints were at distance
`≥ 3` from `e` would itself be at `edgeEdist ≥ 3` from `e`, contradicting
tightness. -/
theorem vertEdist_le_three' (ht : Tight G 3) (he : e ∈ G.edgeSet) {w : V}
    (hw : ∃ z, G.Adj w z) : vertEdist G w e ≤ ((3 : ℕ) : ℕ∞) := by
  obtain ⟨z, hz⟩ := hw
  rcases min_lt_iff.mp (tight_min' ht he hz) with h | h
  · exact le_of_lt h
  · calc vertEdist G w e ≤ vertEdist G z e + 1 := vertEdist_step hz e
      _ ≤ ((2 : ℕ) : ℕ∞) + 1 :=
        add_le_add (enat_le_of_lt_natCast (m := 2) h (by norm_num)) le_rfl
      _ = ((3 : ℕ) : ℕ∞) := by push_cast; ring

omit [Finite V] in
theorem vertEdist_le_three (hC : Config G d e) (w : V) : vertEdist G w e ≤ ((3 : ℕ) : ℕ∞) :=
  vertEdist_le_three' hC.tight hC.mem (hC.noIsolated w)

omit [Finite V] in
/-- (a), for a single non-isolated vertex. -/
theorem layer_cover' (ht : Tight G 3) (he : e ∈ G.edgeSet) {w : V} (hw : ∃ z, G.Adj w z) :
    ∃ k ≤ 3, w ∈ layer G e k := by
  obtain ⟨k, hk, hkw⟩ := exists_natCast_of_le (vertEdist_le_three' ht he hw)
  exact ⟨k, hk, hkw⟩

/-- (a) Every vertex is within distance `3` of `e`.  Equivalently `L₄ = ∅`.
Proof idea: an edge both of whose endpoints are at distance `≥ 3` from `e` is
itself at distance `≥ 3` from `e`, contradicting tightness. -/
theorem layer_cover (hC : Config G d e) :
    ∀ w : V, ∃ k ≤ 3, w ∈ layer G e k :=
  fun w => layer_cover' hC.tight hC.mem (hC.noIsolated w)

omit [Finite V] in
/-- (b) `L₃` is an independent set. -/
theorem layer3_independent' (ht : Tight G 3) (he : e ∈ G.edgeSet) :
    ∀ x ∈ layer G e 3, ∀ y ∈ layer G e 3, ¬ G.Adj x y := by
  intro x hx y hy hxy
  have h := tight_min' ht he hxy
  rw [mem_layer_iff.mp hx, mem_layer_iff.mp hy, min_self] at h
  exact absurd h (lt_irrefl _)

/-- (b) `L₃` is an independent set. -/
theorem layer3_independent (hC : Config G d e) :
    ∀ x ∈ layer G e 3, ∀ y ∈ layer G e 3, ¬ G.Adj x y :=
  layer3_independent' hC.tight hC.mem

omit [Finite V] in
/-- (b) `N(L₃) ⊆ L₂`. -/
theorem neighbors_layer3' (ht : Tight G 3) (he : e ∈ G.edgeSet) :
    ∀ x ∈ layer G e 3, ∀ y, G.Adj x y → y ∈ layer G e 2 := by
  intro x hx y hxy
  obtain ⟨k, hk3, hky⟩ := layer_cover' ht he ⟨x, hxy.symm⟩
  have hne : k ≠ 3 := by
    rintro rfl
    exact layer3_independent' ht he x hx y hky hxy
  have hstep : ((3 : ℕ) : ℕ∞) ≤ (k : ℕ∞) + 1 := by
    have h := vertEdist_step hxy e
    rwa [mem_layer_iff.mp hx, mem_layer_iff.mp hky] at h
  have h3k : 3 ≤ k + 1 := by
    have : ((3 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by push_cast; exact hstep
    exact_mod_cast this
  have : k = 2 := by omega
  exact this ▸ hky

/-- (b) `N(L₃) ⊆ L₂`. -/
theorem neighbors_layer3 (hC : Config G d e) :
    ∀ x ∈ layer G e 3, ∀ y, G.Adj x y → y ∈ layer G e 2 :=
  neighbors_layer3' hC.tight hC.mem

/-- (c) Breadth-first layer property: adjacent vertices sit in layers whose
indices differ by at most one.  Nothing about tightness is used here. -/
theorem adj_layer_close (hC : Config G d e) {i j : ℕ} :
    ∀ x ∈ layer G e i, ∀ y ∈ layer G e j, G.Adj x y → (i : ℤ) - j ≤ 1 ∧ (j : ℤ) - i ≤ 1 := by
  intro x hx y hy hxy
  have step : ∀ {a b : V} {m n : ℕ}, a ∈ layer G e m → b ∈ layer G e n → G.Adj a b →
      m ≤ n + 1 := by
    intro a b m n ha hb hab
    have h := vertEdist_step hab e
    rw [mem_layer_iff.mp ha, mem_layer_iff.mp hb] at h
    have : ((m : ℕ) : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by push_cast; exact h
    exact_mod_cast this
  have h₁ : i ≤ j + 1 := step hx hy hxy
  have h₂ : j ≤ i + 1 := step hy hx hxy.symm
  omega

/-- A vertex of `L_{k+1}` has at most `d - 1` neighbours in `L_{k+2}`: one of its
at most `d` incident edges is spent on its parent in `L_k`. -/
theorem ncard_neighbors_next_le (hdeg : MaxDegLE G d) {k : ℕ} {p : V}
    (hp : p ∈ layer G e (k + 1)) :
    (G.neighborSet p ∩ layer G e (k + 1 + 1)).ncard ≤ d - 1 := by
  obtain ⟨q, hq1, hq2⟩ :=
    exists_adj_vertEdist_eq (G := G) (e := e) (w := p) (k := k) (mem_layer_iff.mp hp)
  have hsub : G.neighborSet p ∩ layer G e (k + 1 + 1) ⊆ G.neighborSet p \ {q} := by
    rintro w ⟨hw1, hw2⟩
    refine ⟨hw1, ?_⟩
    intro hmem
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    have := layer_index_unique hw2 (mem_layer_iff.mpr hq2)
    omega
  have hqmem : q ∈ G.neighborSet p := hq1
  have hcard := Set.ncard_sdiff_singleton_add_one hqmem (Set.toFinite _)
  have hd := hdeg p
  have hmono := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- (d) `|L₁| ≤ 2(d-1)`. -/
theorem card_layer1' (hdeg : MaxDegLE G d) (he : e ∈ G.edgeSet) :
    (layer G e 1).ncard ≤ 2 * (d - 1) := by
  revert he
  induction e using Sym2.ind with
  | _ a b =>
    intro he
    have hab : G.Adj a b := he
    -- `L₁` misses both endpoints and consists of neighbours of one of them
    have hsub : layer G s(a, b) 1 ⊆ (G.neighborSet a \ {b}) ∪ (G.neighborSet b \ {a}) := by
      intro w hw
      have hw1 : vertEdist G w s(a, b) = ((1 : ℕ) : ℕ∞) := mem_layer_iff.mp hw
      have hnotmem : w ∉ s(a, b) := by
        intro hmem
        rw [vertEdist_eq_zero_iff.mpr hmem] at hw1
        exact absurd hw1.symm (by simp)
      have hwa : w ≠ a := fun h => hnotmem (h ▸ Sym2.mem_mk_left a b)
      have hwb : w ≠ b := fun h => hnotmem (h ▸ Sym2.mem_mk_right a b)
      rw [vertEdist_mk] at hw1
      rcases min_cases (G.edist w a) (G.edist w b) with ⟨heq, -⟩ | ⟨heq, -⟩
      · rw [heq] at hw1
        refine Or.inl ⟨?_, ?_⟩
        · exact (SimpleGraph.edist_eq_one_iff_adj.mp (by exact_mod_cast hw1)).symm
        · simpa using hwb
      · rw [heq] at hw1
        refine Or.inr ⟨?_, ?_⟩
        · exact (SimpleGraph.edist_eq_one_iff_adj.mp (by exact_mod_cast hw1)).symm
        · simpa using hwa
    have hna : (G.neighborSet a \ {b}).ncard ≤ d - 1 := by
      have hmem : b ∈ G.neighborSet a := hab
      have h := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
      have := hdeg a
      omega
    have hnb : (G.neighborSet b \ {a}).ncard ≤ d - 1 := by
      have hmem : a ∈ G.neighborSet b := hab.symm
      have h := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
      have := hdeg b
      omega
    calc (layer G s(a, b) 1).ncard
        ≤ ((G.neighborSet a \ {b}) ∪ (G.neighborSet b \ {a})).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (G.neighborSet a \ {b}).ncard + (G.neighborSet b \ {a}).ncard :=
          Set.ncard_union_le _ _
      _ ≤ (d - 1) + (d - 1) := Nat.add_le_add hna hnb
      _ = 2 * (d - 1) := by ring

/-- (d) `|L₁| ≤ 2(d-1)`. -/
theorem card_layer1 (hC : Config G d e) : (layer G e 1).ncard ≤ 2 * (d - 1) :=
  card_layer1' hC.maxDeg hC.mem

/-- (d) `|L_{k+2}| ≤ (d-1)|L_{k+1}|`, by a fibre count over the parent map.
This is the `Finset` fallback. -/
theorem card_layer_succ' (hdeg : MaxDegLE G d) {k : ℕ} :
    (layer G e (k + 1 + 1)).ncard ≤ (d - 1) * (layer G e (k + 1)).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- every vertex of `L_{k+2}` has a parent in `L_{k+1}`
  have hpar : ∀ w : V, ∃ p : V,
      w ∈ layer G e (k + 1 + 1) → (G.Adj w p ∧ p ∈ layer G e (k + 1)) := by
    intro w
    by_cases hw : w ∈ layer G e (k + 1 + 1)
    · obtain ⟨p, hp1, hp2⟩ :=
        exists_adj_vertEdist_eq (G := G) (e := e) (w := w) (k := k + 1) (mem_layer_iff.mp hw)
      exact ⟨p, fun _ => ⟨hp1, hp2⟩⟩
    · exact ⟨w, fun h => absurd h hw⟩
  choose f hf using hpar
  rw [Set.ncard_eq_toFinset_card' (layer G e (k + 1 + 1)),
    Set.ncard_eq_toFinset_card' (layer G e (k + 1))]
  refine Finset.card_le_mul_card_image_of_maps_to (f := f) ?_ (d - 1) ?_
  · intro w hw
    exact Set.mem_toFinset.mpr (hf w (Set.mem_toFinset.mp hw)).2
  · intro p hp
    have hpk : p ∈ layer G e (k + 1) := Set.mem_toFinset.mp hp
    have hsub : {w ∈ (layer G e (k + 1 + 1)).toFinset | f w = p} ⊆
        (G.neighborSet p ∩ layer G e (k + 1 + 1)).toFinset := by
      intro w hw
      simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff] at hw ⊢
      exact ⟨(hw.2 ▸ (hf w hw.1).1).symm, hw.1⟩
    calc ({w ∈ (layer G e (k + 1 + 1)).toFinset | f w = p}).card
        ≤ ((G.neighborSet p ∩ layer G e (k + 1 + 1)).toFinset).card := Finset.card_le_card hsub
      _ = (G.neighborSet p ∩ layer G e (k + 1 + 1)).ncard := (Set.ncard_eq_toFinset_card' _).symm
      _ ≤ d - 1 := ncard_neighbors_next_le hdeg hpk

/-- (d) `|L_{k+1}| ≤ (d-1)|L_k|` for `k = 1, 2`.

`hk' : k ≤ 2` is not used — the bound holds for every `k ≥ 1` — but the statement
is left as planned. -/
theorem card_layer_succ (hC : Config G d e) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2) :
    (layer G e (k + 1)).ncard ≤ (d - 1) * (layer G e k).ncard := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact card_layer_succ' hC.maxDeg

/-- (e) The vertex bound `n ≤ N₀(d) = 2 + 2(d-1) + 2(d-1)² + 2(d-1)³`.
For `d = 4` this is `80`, which is what makes the search finite. -/
theorem card_vertices_le (hC : Config G d e) :
    Nat.card V ≤ 2 + 2 * (d - 1) + 2 * (d - 1) ^ 2 + 2 * (d - 1) ^ 3 := by
  have hcov : (Set.univ : Set V) ⊆
      layer G e 0 ∪ layer G e 1 ∪ layer G e 2 ∪ layer G e 3 := by
    intro w _
    obtain ⟨k, hk3, hkw⟩ := layer_cover hC w
    interval_cases k
    · exact Or.inl (Or.inl (Or.inl hkw))
    · exact Or.inl (Or.inl (Or.inr hkw))
    · exact Or.inl (Or.inr hkw)
    · exact Or.inr hkw
  have h0 : (layer G e 0).ncard ≤ 2 := by
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (ncard_setOf_mem_le_two e)
    intro w hw
    exact vertEdist_eq_zero_iff.mp (by simpa using mem_layer_iff.mp hw)
  have h1 : (layer G e 1).ncard ≤ 2 * (d - 1) := card_layer1 hC
  have h2 : (layer G e 2).ncard ≤ 2 * (d - 1) ^ 2 := by
    have h := card_layer_succ hC (k := 1) le_rfl (by norm_num)
    norm_num at h
    refine le_trans h ?_
    calc (d - 1) * (layer G e 1).ncard ≤ (d - 1) * (2 * (d - 1)) := Nat.mul_le_mul_left _ h1
      _ = 2 * (d - 1) ^ 2 := by ring
  have h3 : (layer G e 3).ncard ≤ 2 * (d - 1) ^ 3 := by
    have h := card_layer_succ hC (k := 2) (by norm_num) le_rfl
    norm_num at h
    refine le_trans h ?_
    calc (d - 1) * (layer G e 2).ncard ≤ (d - 1) * (2 * (d - 1) ^ 2) := Nat.mul_le_mul_left _ h2
      _ = 2 * (d - 1) ^ 3 := by ring
  calc Nat.card V = (Set.univ : Set V).ncard := (Set.ncard_univ V).symm
    _ ≤ (layer G e 0 ∪ layer G e 1 ∪ layer G e 2 ∪ layer G e 3).ncard :=
        Set.ncard_le_ncard hcov (Set.toFinite _)
    _ ≤ (layer G e 0 ∪ layer G e 1 ∪ layer G e 2).ncard + (layer G e 3).ncard :=
        Set.ncard_union_le _ _
    _ ≤ ((layer G e 0 ∪ layer G e 1).ncard + (layer G e 2).ncard) + (layer G e 3).ncard :=
        Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ (((layer G e 0).ncard + (layer G e 1).ncard) + (layer G e 2).ncard)
          + (layer G e 3).ncard :=
        Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_union_le _ _) _) _
    _ ≤ 2 + 2 * (d - 1) + 2 * (d - 1) ^ 2 + 2 * (d - 1) ^ 3 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3

/-- Proved en route and used as a sanity check: a tight graph has diameter
at most `4`. -/
theorem diam_le_four (hC : Config G d e) : ∀ x y : V, G.edist x y ≤ 4 := by
  intro x y
  obtain ⟨a, ha⟩ := hC.noIsolated x
  obtain ⟨b, hb⟩ := hC.noIsolated y
  have h := hC.tight s(x, a) ha s(y, b) hb
  rw [edgeEdist_eq_min_four] at h
  have hxa : G.edist x a = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr ha
  have hby : G.edist b y = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hb.symm
  rcases min_lt_iff.mp h with h' | h' <;> rcases min_lt_iff.mp h' with h'' | h''
  · exact le_trans (le_of_lt h'') (by norm_num)
  · calc G.edist x y ≤ G.edist x b + G.edist b y := SimpleGraph.edist_triangle
      _ ≤ ((2 : ℕ) : ℕ∞) + 1 :=
        add_le_add (enat_le_of_lt_natCast (m := 2) h'' (by norm_num)) (le_of_eq hby)
      _ ≤ 4 := by norm_num
  · calc G.edist x y ≤ G.edist x a + G.edist a y := SimpleGraph.edist_triangle
      _ ≤ 1 + ((2 : ℕ) : ℕ∞) :=
        add_le_add (le_of_eq hxa) (enat_le_of_lt_natCast (m := 2) h'' (by norm_num))
      _ ≤ 4 := by norm_num
  · calc G.edist x y ≤ G.edist x b + G.edist b y := SimpleGraph.edist_triangle
      _ ≤ (G.edist x a + G.edist a b) + G.edist b y :=
        add_le_add SimpleGraph.edist_triangle le_rfl
      _ ≤ (1 + ((2 : ℕ) : ℕ∞)) + 1 :=
        add_le_add (add_le_add (le_of_eq hxa)
          (enat_le_of_lt_natCast (m := 2) h'' (by norm_num))) (le_of_eq hby)
      _ ≤ 4 := by norm_num

/-! ### The counting bound

WHAT CHANGED, AND WHY.

The first intended definition of `countingBound` was a `Finset` maximum of
`1 + a + b + c + φ + g` over the feasible tuples, with `countingBound_four_le`
falling to `decide`.  That is not viable: at `d = 4` the feasible box for
`(a, b, c, φ, g)` has side up to `216` in five variables (`~10¹¹` points per
profile, times ~5800 profiles), so the `decide` would never terminate in the
kernel.  An alternative was sanctioned early — "prove the bound
symbolically (the linear-programming dual)" — which is what is done here.

The dual certificate, in full:

* `2m = Σ_v deg v` (handshake).
* Split the sum at `L₃`.  Every vertex of positive degree lies in
  `L₀ ∪ L₁ ∪ L₂ ∪ L₃` (`layer_cover'`), so
  `Σ_{v ∉ L₃} deg v ≤ d·(|L₀| + |L₁| + |L₂|) ≤ d·(2 + n₁ + n₂)`.
* `N(L₃) ⊆ L₂` (`neighbors_layer3'`), so `Σ_{v ∈ L₃} deg v = e(L₂, L₃)`; counting
  that sum from the `L₂` side and using `ncard_neighbors_next_le` gives
  `e(L₂, L₃) ≤ (d-1)·n₂`.

Hence `2m ≤ d(2 + n₁ + n₂) + (d-1)n₂`.  At `d = 4`, `n₁ ≤ 6`, `n₂ ≤ 18` this is
`8 + 24 + 72 + 54 = 158`, i.e. `m ≤ 79` — the *same* value the full five-variable
LP attains (the LP optimum `1+6+0+18+0+54 = 79` at profile `(6,18,54)`), so
nothing is lost by taking the dual.

Consequence to be aware of: this `countingBound` does not depend on `n₃`, so it
cannot by itself produce the 123-profile split.  The split is instead
obtained from a *second*, complementary counting bound —
`two_mul_edgeCount_le_card` below — which does see `n₃`; the two together cut the
profile space to exactly the 123 triples, matching the LP prefilter on the nose.
-/

/-- The counting lemma's bound at a given layer profile: the LP dual value.
Computable, so the `d = 4` specialisation is pure `Nat` arithmetic. -/
def countingBound (d n₁ n₂ n₃ : ℕ) : ℕ := (d * (2 + n₁ + n₂) + (d - 1) * n₂) / 2

omit [Finite V] in
/-- `G.degree` is bounded by `d` when `MaxDegLE G d`. -/
theorem degree_le_of_maxDegLE [Fintype V] [DecidableRel G.Adj] (hdeg : MaxDegLE G d) (v : V) :
    G.degree v ≤ d := by
  have h : (G.neighborSet v).ncard = G.degree v := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  rw [← h]
  exact hdeg v

/-- The counting lemma, in doubled form.  Note that `Config.noIsolated` is *not*
assumed: the extremal problem allows isolated vertices, and they contribute
nothing to the degree sum. -/
theorem two_mul_edgeCount_le (hdeg : MaxDegLE G d) (ht : Tight G 3) (he : e ∈ G.edgeSet) :
    2 * edgeCount G ≤ d * (2 + (layer G e 1).ncard + (layer G e 2).ncard)
      + (d - 1) * (layer G e 2).ncard := by
  classical
  have hV : Fintype V := Fintype.ofFinite V
  have hdec : DecidableRel G.Adj := Classical.decRel _
  -- handshake
  have hcount : edgeCount G = G.edgeFinset.card := by
    rw [edgeCount, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hhand : 2 * edgeCount G = ∑ v, G.degree v := by
    rw [hcount, SimpleGraph.sum_degrees_eq_twice_card_edges]
  -- the two halves of the split
  have hA : ∑ v ∈ Finset.univ.filter (fun v => ¬ (v ∈ layer G e 3)), G.degree v
      ≤ d * (2 + (layer G e 1).ncard + (layer G e 2).ncard) := by
    set S : Finset V := Finset.univ.filter (fun v => ¬ (v ∈ layer G e 3) ∧ G.degree v ≠ 0)
      with hS
    have hsub : S ⊆ Finset.univ.filter (fun v => ¬ (v ∈ layer G e 3)) := by
      intro v hv
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv.1
    have heq : ∑ v ∈ S, G.degree v
        = ∑ v ∈ Finset.univ.filter (fun v => ¬ (v ∈ layer G e 3)), G.degree v := by
      refine Finset.sum_subset hsub ?_
      intro v hv hvS
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv hvS
      by_contra hne
      exact hvS ⟨hv, hne⟩
    -- vertices of positive degree outside `L₃` lie in `L₀ ∪ L₁ ∪ L₂`
    have hss : S ⊆ (layer G e 0 ∪ layer G e 1 ∪ layer G e 2).toFinset := by
      intro v hv
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨hv3, hvd⟩ := hv
      have hnoniso : ∃ z, G.Adj v z := by
        by_contra hc
        push_neg at hc
        apply hvd
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
        ext z
        simp [SimpleGraph.mem_neighborFinset, hc z]
      obtain ⟨k, hk3, hkv⟩ := layer_cover' ht he hnoniso
      have hkne : k ≠ 3 := fun h => hv3 (h ▸ hkv)
      simp only [Set.mem_toFinset]
      interval_cases k
      · exact Or.inl (Or.inl hkv)
      · exact Or.inl (Or.inr hkv)
      · exact Or.inr hkv
      · exact absurd rfl hkne
    have hcard : S.card ≤ 2 + (layer G e 1).ncard + (layer G e 2).ncard := by
      have h1 : S.card ≤ (layer G e 0 ∪ layer G e 1 ∪ layer G e 2).ncard := by
        rw [Set.ncard_eq_toFinset_card']
        exact Finset.card_le_card hss
      have h0 : (layer G e 0).ncard ≤ 2 := by
        refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (ncard_setOf_mem_le_two e)
        intro w hw
        exact vertEdist_eq_zero_iff.mp (by simpa using mem_layer_iff.mp hw)
      have h2 : (layer G e 0 ∪ layer G e 1 ∪ layer G e 2).ncard
          ≤ (layer G e 0).ncard + (layer G e 1).ncard + (layer G e 2).ncard :=
        le_trans (Set.ncard_union_le _ _)
          (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
      omega
    rw [← heq]
    calc ∑ v ∈ S, G.degree v ≤ S.card • d :=
          Finset.sum_le_card_nsmul _ _ d (fun v _ => degree_le_of_maxDegLE hdeg v)
      _ = S.card * d := by simp [smul_eq_mul]
      _ ≤ (2 + (layer G e 1).ncard + (layer G e 2).ncard) * d := Nat.mul_le_mul_right _ hcard
      _ = d * (2 + (layer G e 1).ncard + (layer G e 2).ncard) := by ring
  have hB : ∑ v ∈ Finset.univ.filter (fun v => v ∈ layer G e 3), G.degree v
      ≤ (d - 1) * (layer G e 2).ncard := by
    have hfil : Finset.univ.filter (fun v => v ∈ layer G e 3) = (layer G e 3).toFinset := by
      ext v; simp
    have hdeg3 : ∀ v ∈ (layer G e 3).toFinset,
        G.degree v = ((layer G e 2).toFinset.bipartiteAbove G.Adj v).card := by
      intro v hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_bipartiteAbove, Set.mem_toFinset]
      exact ⟨fun h => ⟨neighbors_layer3' ht he v (Set.mem_toFinset.mp hv) u h, h⟩, fun h => h.2⟩
    have hswap := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (r := G.Adj) (s := (layer G e 3).toFinset) (t := (layer G e 2).toFinset)
    rw [hfil, Finset.sum_congr rfl hdeg3, hswap]
    have hfib : ∀ u ∈ (layer G e 2).toFinset,
        ((layer G e 3).toFinset.bipartiteBelow G.Adj u).card ≤ d - 1 := by
      intro u hu
      have hu2 : u ∈ layer G e 2 := Set.mem_toFinset.mp hu
      have hsub : (layer G e 3).toFinset.bipartiteBelow G.Adj u ⊆
          (G.neighborSet u ∩ layer G e 3).toFinset := by
        intro w hw
        simp only [Finset.mem_bipartiteBelow, Set.mem_toFinset, Set.mem_inter_iff] at hw ⊢
        exact ⟨hw.2.symm, hw.1⟩
      calc ((layer G e 3).toFinset.bipartiteBelow G.Adj u).card
          ≤ ((G.neighborSet u ∩ layer G e 3).toFinset).card := Finset.card_le_card hsub
        _ = (G.neighborSet u ∩ layer G e 3).ncard := (Set.ncard_eq_toFinset_card' _).symm
        _ ≤ d - 1 := ncard_neighbors_next_le (k := 1) hdeg hu2
    calc ∑ u ∈ (layer G e 2).toFinset, ((layer G e 3).toFinset.bipartiteBelow G.Adj u).card
        ≤ ∑ _u ∈ (layer G e 2).toFinset, (d - 1) := Finset.sum_le_sum hfib
      _ = ((layer G e 2).toFinset).card * (d - 1) := by simp [Finset.sum_const, mul_comm]
      _ = (layer G e 2).ncard * (d - 1) := by rw [← Set.ncard_eq_toFinset_card']
      _ = (d - 1) * (layer G e 2).ncard := by ring
  calc 2 * edgeCount G = ∑ v, G.degree v := hhand
    _ = (∑ v ∈ Finset.univ.filter (fun v => v ∈ layer G e 3), G.degree v)
          + ∑ v ∈ Finset.univ.filter (fun v => ¬ (v ∈ layer G e 3)), G.degree v :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ (d - 1) * (layer G e 2).ncard
          + d * (2 + (layer G e 1).ncard + (layer G e 2).ncard) := Nat.add_le_add hB hA
    _ = d * (2 + (layer G e 1).ncard + (layer G e 2).ncard)
          + (d - 1) * (layer G e 2).ncard := by ring

/-- The counting lemma: the edge count of a configuration is bounded by the
integer program at its own layer profile. -/
theorem edgeCount_le_countingBound (hC : Config G d e) :
    edgeCount G ≤ countingBound d (layer G e 1).ncard (layer G e 2).ncard
      (layer G e 3).ncard := by
  have key := two_mul_edgeCount_le hC.maxDeg hC.tight hC.mem
  obtain ⟨X, hX⟩ : ∃ X, d * (2 + (layer G e 1).ncard + (layer G e 2).ncard)
      + (d - 1) * (layer G e 2).ncard = X := ⟨_, rfl⟩
  rw [countingBound, hX]
  rw [hX] at key
  omega

/-- The arithmetic maximum at `d = 4` is `79`.  With the dual form of
`countingBound` this is one `omega`. -/
theorem countingBound_four_le (n₁ n₂ n₃ : ℕ)
    (h₁ : n₁ ≤ 6) (h₂ : n₂ ≤ 3 * n₁) (h₃ : n₃ ≤ 3 * n₂) :
    countingBound 4 n₁ n₂ n₃ ≤ 79 := by
  rw [countingBound]
  omega

/-- Every realisable edge count at `d = 4`, `t = 3` is at most `79`.  Stated
separately from `upper_eighty` because the *lower* bound needs it too: in `ℕ`,
`le_csSup` requires `BddAbove`, and this is what supplies it. -/
theorem realised_le_seventy_nine {m : ℕ} (hm : Realised 4 3 m) : m ≤ 79 := by
  obtain ⟨n, G, hdeg, ht, rfl⟩ := hm
  by_cases hE : ∃ f, f ∈ G.edgeSet
  · obtain ⟨f, hf⟩ := hE
    have key := two_mul_edgeCount_le (e := f) hdeg ht hf
    have h1 : (layer G f 1).ncard ≤ 6 := by
      have := card_layer1' (d := 4) hdeg hf
      omega
    have h2 : (layer G f 2).ncard ≤ 3 * (layer G f 1).ncard := by
      have h := card_layer_succ' (e := f) (d := 4) (k := 0) hdeg
      norm_num at h
      exact h
    omega
  · push_neg at hE
    have hempty : G.edgeSet = ∅ := by
      ext f
      simp only [Set.mem_empty_iff_false, iff_false]
      exact hE f
    simp [edgeCount, hempty]

theorem bddAbove_realised : BddAbove {m | Realised 4 3 m} :=
  ⟨79, fun _ hm => realised_le_seventy_nine hm⟩

/-- Corollary: `h 3 4 ≤ 80` with no search at all. -/
theorem upper_eighty : maxEdges 4 3 ≤ 79 :=
  csSup_le' fun _ hm => realised_le_seventy_nine hm

/-! ### The case split

The counting bound above throws `n₃` away, because it charges the whole of
`L₃`'s degree sum to `e(L₂, L₃) ≤ (d-1)|L₂|`.  Charging it to `L₃` instead —
every vertex of `L₃` has degree at most `d` — gives a second bound that is weaker
on its own but depends on `n₃`, and the two together are exactly what cuts the
profile space to 123 triples.
-/

/-- The complementary counting bound: every vertex of positive degree lies in
`L₀ ∪ L₁ ∪ L₂ ∪ L₃` and has degree at most `d`.  As with
`two_mul_edgeCount_le`, `Config.noIsolated` is not assumed — isolated vertices
are simply not counted. -/
theorem two_mul_edgeCount_le_card (hdeg : MaxDegLE G d) (ht : Tight G 3)
    (he : e ∈ G.edgeSet) :
    2 * edgeCount G
      ≤ d * (2 + (layer G e 1).ncard + (layer G e 2).ncard + (layer G e 3).ncard) := by
  classical
  have hV : Fintype V := Fintype.ofFinite V
  have hdec : DecidableRel G.Adj := Classical.decRel _
  have hcount : edgeCount G = G.edgeFinset.card := by
    rw [edgeCount, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hhand : 2 * edgeCount G = ∑ v, G.degree v := by
    rw [hcount, SimpleGraph.sum_degrees_eq_twice_card_edges]
  set S : Finset V := Finset.univ.filter (fun v => G.degree v ≠ 0) with hS
  have heq : ∑ v ∈ S, G.degree v = ∑ v, G.degree v := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro v _ hvS
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hvS
    exact hvS
  have hss : S ⊆ (layer G e 0 ∪ layer G e 1 ∪ layer G e 2 ∪ layer G e 3).toFinset := by
    intro v hv
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hnoniso : ∃ z, G.Adj v z := by
      by_contra hc
      push_neg at hc
      apply hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext z
      simp [SimpleGraph.mem_neighborFinset, hc z]
    obtain ⟨k, hk3, hkv⟩ := layer_cover' ht he hnoniso
    simp only [Set.mem_toFinset]
    interval_cases k
    · exact Or.inl (Or.inl (Or.inl hkv))
    · exact Or.inl (Or.inl (Or.inr hkv))
    · exact Or.inl (Or.inr hkv)
    · exact Or.inr hkv
  have hcard : S.card
      ≤ 2 + (layer G e 1).ncard + (layer G e 2).ncard + (layer G e 3).ncard := by
    have h1 : S.card ≤ (layer G e 0 ∪ layer G e 1 ∪ layer G e 2 ∪ layer G e 3).ncard := by
      rw [Set.ncard_eq_toFinset_card']
      exact Finset.card_le_card hss
    have h0 : (layer G e 0).ncard ≤ 2 := by
      refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (ncard_setOf_mem_le_two e)
      intro w hw
      exact vertEdist_eq_zero_iff.mp (by simpa using mem_layer_iff.mp hw)
    have h2 : (layer G e 0 ∪ layer G e 1 ∪ layer G e 2 ∪ layer G e 3).ncard
        ≤ (layer G e 0).ncard + (layer G e 1).ncard + (layer G e 2).ncard
          + (layer G e 3).ncard :=
      le_trans (Set.ncard_union_le _ _)
        (Nat.add_le_add_right (le_trans (Set.ncard_union_le _ _)
          (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _)
    omega
  calc 2 * edgeCount G = ∑ v ∈ S, G.degree v := by rw [hhand, heq]
    _ ≤ S.card • d := Finset.sum_le_card_nsmul _ _ d (fun v _ => degree_le_of_maxDegLE hdeg v)
    _ = S.card * d := by simp [smul_eq_mul]
    _ ≤ (2 + (layer G e 1).ncard + (layer G e 2).ncard + (layer G e 3).ncard) * d :=
        Nat.mul_le_mul_right _ hcard
    _ = d * (2 + (layer G e 1).ncard + (layer G e 2).ncard + (layer G e 3).ncard) := by ring

/-- The 123 layer profiles that admit `71` edges at `d = 4`.  Each entry names
one cube of the cube-and-conquer sweep; the certificate for
`(6, n₂, n₃)` is `cube_n1_6_n2_<n₂>_n3_<n₃>.lrat`.

The list is `{6} × {16,17,18} × [28 - n₂, 3n₂]`, which
`profile_mem_surviving` proves exhaustive and which agrees entry-for-entry with
the independently computed prefilter in `independent/layer_lp.py`. -/
def survivingProfiles : List (ℕ × ℕ × ℕ) :=
  -- `n₂ = 16`: `12 ≤ n₃ ≤ 48` (37 profiles)
  [(6, 16, 12), (6, 16, 13), (6, 16, 14), (6, 16, 15), (6, 16, 16), (6, 16, 17), (6, 16, 18),
  (6, 16, 19), (6, 16, 20), (6, 16, 21), (6, 16, 22), (6, 16, 23), (6, 16, 24), (6, 16, 25),
  (6, 16, 26), (6, 16, 27), (6, 16, 28), (6, 16, 29), (6, 16, 30), (6, 16, 31), (6, 16, 32),
  (6, 16, 33), (6, 16, 34), (6, 16, 35), (6, 16, 36), (6, 16, 37), (6, 16, 38), (6, 16, 39),
  (6, 16, 40), (6, 16, 41), (6, 16, 42), (6, 16, 43), (6, 16, 44), (6, 16, 45), (6, 16, 46),
  (6, 16, 47), (6, 16, 48),
  -- `n₂ = 17`: `11 ≤ n₃ ≤ 51` (41 profiles)
  (6, 17, 11), (6, 17, 12), (6, 17, 13), (6, 17, 14), (6, 17, 15), (6, 17, 16), (6, 17, 17),
  (6, 17, 18), (6, 17, 19), (6, 17, 20), (6, 17, 21), (6, 17, 22), (6, 17, 23), (6, 17, 24),
  (6, 17, 25), (6, 17, 26), (6, 17, 27), (6, 17, 28), (6, 17, 29), (6, 17, 30), (6, 17, 31),
  (6, 17, 32), (6, 17, 33), (6, 17, 34), (6, 17, 35), (6, 17, 36), (6, 17, 37), (6, 17, 38),
  (6, 17, 39), (6, 17, 40), (6, 17, 41), (6, 17, 42), (6, 17, 43), (6, 17, 44), (6, 17, 45),
  (6, 17, 46), (6, 17, 47), (6, 17, 48), (6, 17, 49), (6, 17, 50), (6, 17, 51),
  -- `n₂ = 18`: `10 ≤ n₃ ≤ 54` (45 profiles)
  (6, 18, 10), (6, 18, 11), (6, 18, 12), (6, 18, 13), (6, 18, 14), (6, 18, 15), (6, 18, 16),
  (6, 18, 17), (6, 18, 18), (6, 18, 19), (6, 18, 20), (6, 18, 21), (6, 18, 22), (6, 18, 23),
  (6, 18, 24), (6, 18, 25), (6, 18, 26), (6, 18, 27), (6, 18, 28), (6, 18, 29), (6, 18, 30),
  (6, 18, 31), (6, 18, 32), (6, 18, 33), (6, 18, 34), (6, 18, 35), (6, 18, 36), (6, 18, 37),
  (6, 18, 38), (6, 18, 39), (6, 18, 40), (6, 18, 41), (6, 18, 42), (6, 18, 43), (6, 18, 44),
  (6, 18, 45), (6, 18, 46), (6, 18, 47), (6, 18, 48), (6, 18, 49), (6, 18, 50), (6, 18, 51),
  (6, 18, 52), (6, 18, 53), (6, 18, 54)]

/-- `survivingProfiles` really does have 123 entries — the number of cubes in the
sweep.  A mismatch here would mean a certificate without a case or a case without
a certificate. -/
theorem survivingProfiles_length : survivingProfiles.length = 123 := by decide

/-- The arithmetic half of the case split, separated out so that the graph
reasoning and the 123-way enumeration do not have to be read together. -/
theorem mem_survivingProfiles_of {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = 6) (h₂lo : 16 ≤ n₂)
    (h₂hi : n₂ ≤ 18) (h₃lo : 28 ≤ n₂ + n₃) (h₃hi : n₃ ≤ 3 * n₂) :
    (n₁, n₂, n₃) ∈ survivingProfiles := by
  subst h₁
  interval_cases n₂
  · have hlo : 12 ≤ n₃ := by omega
    have hhi : n₃ ≤ 48 := by omega
    interval_cases n₃ <;> decide
  · have hlo : 11 ≤ n₃ := by omega
    have hhi : n₃ ≤ 51 := by omega
    interval_cases n₃ <;> decide
  · have hlo : 10 ≤ n₃ := by omega
    have hhi : n₃ ≤ 54 := by omega
    interval_cases n₃ <;> decide

/-- A graph with `71` edges has one of
the 123 layer profiles, from *every* base edge.  The two counting bounds pull in
different directions: `two_mul_edgeCount_le` forces `n₁ = 6` and `n₂ ≥ 16`, and
`two_mul_edgeCount_le_card` then forces `n₂ + n₃ ≥ 28`.

Primed form, per this file's convention: `Config.noIsolated` is *not* assumed,
because the extremal problem does not exclude isolated vertices and the
conditional theorem in `Statement.lean` quantifies over arbitrary graphs. -/
theorem profile_mem_surviving' (hdeg : MaxDegLE G 4) (ht : Tight G 3)
    (he : e ∈ G.edgeSet) (hm : 71 ≤ edgeCount G) :
    layerProfile G e ∈ survivingProfiles := by
  have h1 : (layer G e 1).ncard ≤ 6 := by
    have := card_layer1' (d := 4) hdeg he
    omega
  have h2 : (layer G e 2).ncard ≤ 3 * (layer G e 1).ncard := by
    have h := card_layer_succ' (e := e) (d := 4) (k := 0) hdeg
    norm_num at h
    exact h
  have h3 : (layer G e 3).ncard ≤ 3 * (layer G e 2).ncard := by
    have h := card_layer_succ' (e := e) (d := 4) (k := 1) hdeg
    norm_num at h
    exact h
  have hA := two_mul_edgeCount_le hdeg ht he
  have hB := two_mul_edgeCount_le_card hdeg ht he
  exact mem_survivingProfiles_of (by omega) (by omega) (by omega) (by omega) h3

theorem profile_mem_surviving (hC : Config G 4 e) (hm : 71 ≤ edgeCount G) :
    ((layer G e 1).ncard, (layer G e 2).ncard, (layer G e 3).ncard)
      ∈ survivingProfiles :=
  profile_mem_surviving' hC.maxDeg hC.tight hC.mem hm

end H34
