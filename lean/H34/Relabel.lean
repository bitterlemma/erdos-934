/-
Erdős problem #934 — the layered relabelling.

Step 4 of `exists_canonical` (H34/Canonical.lean), and the only step with real
content.  Given a tight graph with no isolated vertices and a distinguished base
edge, this file numbers the vertices `0, 1, 2, …` so that

  * the BFS layers from the base edge come out as *contiguous blocks*, in order;
  * `v₀` gets index `0` and the other endpoint of the base edge gets index `1`;
  * inside each block, the least-index parent in the *previous* block is
    non-decreasing.

The third is the encoder's symmetry breaking and the reason the file exists.  It
is what makes the numbering a recursion rather than a formula: layer `k`'s order
is defined in terms of indices already assigned to layer `k-1`.  `kappa` is that
recursion and `idx` reads it off.

Two design points worth stating, because both are places where a plausible
variant would be wrong.

*The junk value.*  `kappa (k+1) v` is an `sInf` over the indices of `v`'s parents
together with `Fintype.card W`, so a vertex with no parent in layer `k` sorts
*above* every vertex that has one, rather than below it.  That is the same
convention `Canonical.minParent` uses, and the two have to agree exactly, since
`minParentMono` is proved by identifying them.

*The tiebreak.*  Many vertices share a least parent, so `kappa` alone does not
order a layer — it only has to be *monotone* along it.  `packed` pairs it with an
injective `tie` as `kappa v * (card W + 1) + tie v`, which is a lexicographic
order that `Nat.div` decodes: `Rank.fst_le_of_lex_le` recovers monotonicity in
`kappa`, `Rank.lex_injective` recovers injectivity from `tie`.

Nothing here mentions `Fin (2 + n₁ + n₂ + n₃)` or `blockIdx`; the translation
into the encoder's layout is `Canonical.lean`'s job.
-/
import H34.Reduction
import H34.Rank

namespace H34

namespace Relabel

open Finset

variable {W : Type} [Fintype W]

/-- The input to the relabelling, bundled so that the recursion carries one
argument rather than six.  `hnoiso` is what step 1 (`H34.Support`) supplies. -/
structure Data (W : Type) [Fintype W] where
  /-- the graph being relabelled -/
  H : SimpleGraph W
  /-- the base-edge endpoint that becomes vertex `0`; chosen of maximum degree -/
  v₀ : W
  /-- the other base-edge endpoint, which becomes vertex `1` -/
  u₀ : W
  /-- the base edge -/
  hadj : H.Adj v₀ u₀
  /-- tightness, which is what confines the vertices to four layers -/
  htight : Tight H 3
  /-- no isolated vertices, so every vertex really is in a layer -/
  hnoiso : ∀ v : W, ∃ z, H.Adj v z

namespace Data

variable (D : Data W)

/-- The base edge, as a `Sym2`. -/
def e₀ : Sym2 W := s(D.v₀, D.u₀)

theorem mem_edgeSet : D.e₀ ∈ D.H.edgeSet := D.hadj

theorem v₀_ne_u₀ : D.v₀ ≠ D.u₀ := D.hadj.ne

end Data

/-! ### Which layer a vertex is in -/

open scoped Classical in
/-- The layer index of `v`.  Total by fiat: a vertex in none of layers `0,1,2` is
declared to be in layer `3`, and `lay_mem` shows that for a graph with no
isolated vertices the declaration is correct. -/
noncomputable def lay (D : Data W) (v : W) : ℕ :=
  if v ∈ layer D.H D.e₀ 0 then 0
  else if v ∈ layer D.H D.e₀ 1 then 1
  else if v ∈ layer D.H D.e₀ 2 then 2 else 3

variable {D : Data W}

theorem lay_lt_four (v : W) : lay D v < 4 := by
  unfold lay; split_ifs <;> omega

theorem lay_mem (v : W) : v ∈ layer D.H D.e₀ (lay D v) := by
  obtain ⟨k, hk3, hkv⟩ := layer_cover' D.htight D.mem_edgeSet (D.hnoiso v)
  unfold lay
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · interval_cases k
    · exact absurd hkv h0
    · exact absurd hkv h1
    · exact absurd hkv h2
    · exact hkv

theorem lay_eq {v : W} {k : ℕ} (h : v ∈ layer D.H D.e₀ k) : lay D v = k :=
  (layer_index_unique (lay_mem v) h)

/-- The layer, as a `Finset`.  Defined by the *total* function `lay` rather than
by membership in `layer`, which is what makes `card_eq_sum_lay` a one-liner. -/
noncomputable def Lay (D : Data W) (k : ℕ) : Finset W :=
  Finset.univ.filter (fun v => lay D v = k)

theorem mem_Lay {v : W} {k : ℕ} : v ∈ Lay D k ↔ lay D v = k := by
  simp [Lay]

theorem mem_Lay_self (v : W) : v ∈ Lay D (lay D v) := mem_Lay.mpr rfl

theorem card_eq_sum_lay : Fintype.card W = ∑ k ∈ range 4, (Lay D k).card := by
  rw [← Finset.card_univ]
  exact Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_range.mpr (lay_lt_four v))

theorem layer_ncard {k : ℕ} (hk : k ≤ 3) : (layer D.H D.e₀ k).ncard = (Lay D k).card := by
  have hcoe : layer D.H D.e₀ k = ↑(Lay D k) := by
    ext x
    simp only [Lay, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨fun h => lay_eq h, fun h => h ▸ lay_mem x⟩
  rw [hcoe, Set.ncard_coe_finset]

/-- Layer `0` is exactly the base edge. -/
theorem mem_Lay_zero {v : W} : v ∈ Lay D 0 ↔ (v = D.v₀ ∨ v = D.u₀) := by
  rw [mem_Lay]
  constructor
  · intro h
    have hv : v ∈ layer D.H D.e₀ 0 := h ▸ lay_mem v
    have hmem : v ∈ D.e₀ := vertEdist_eq_zero_iff.mp (by simpa using mem_layer_iff.mp hv)
    rw [Data.e₀, Sym2.mem_iff] at hmem
    exact hmem
  · intro h
    refine lay_eq (mem_layer_iff.mpr ?_)
    have hmem : v ∈ D.e₀ := by
      rw [Data.e₀, Sym2.mem_iff]
      exact h
    simpa using vertEdist_eq_zero_iff.mpr hmem

theorem card_Lay_zero : (Lay D 0).card = 2 := by
  classical
  rw [Finset.card_eq_two]
  refine ⟨D.v₀, D.u₀, D.v₀_ne_u₀, ?_⟩
  ext x
  simp [mem_Lay_zero]

/-! ### Offsets: where each block starts -/

/-- The first index of block `k`. -/
noncomputable def off (D : Data W) (k : ℕ) : ℕ := ∑ j ∈ range k, (Lay D j).card

theorem off_succ (k : ℕ) : off D (k + 1) = off D k + (Lay D k).card :=
  Finset.sum_range_succ _ _

theorem off_zero : off D 0 = 0 := rfl

theorem off_one : off D 1 = 2 := by rw [off_succ, off_zero, card_Lay_zero]

theorem off_mono {a b : ℕ} (h : a ≤ b) : off D a ≤ off D b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem off_four : off D 4 = Fintype.card W := by
  rw [off, card_eq_sum_lay]

/-! ### The keys -/

/-- An injective tiebreak, used only to make the sort total. -/
noncomputable def tie (v : W) : ℕ := ((Fintype.equivFin W) v : ℕ)

theorem tie_lt (v : W) : tie v < Fintype.card W + 1 :=
  Nat.lt_succ_of_lt (Fintype.equivFin W v).2

theorem tie_injective {v w : W} (h : tie v = tie w) : v = w := by
  have : (Fintype.equivFin W) v = (Fintype.equivFin W) w := Fin.val_injective h
  exact (Fintype.equivFin W).injective this

open scoped Classical in
/-- The sort key of layer `k`: for `k = 0`, "is this `v₀`"; for `k+1`, the least
index already assigned to a parent in layer `k`, or `Fintype.card W` when there
is no parent.  The junk value is deliberately *above* every real index, matching
`Canonical.minParent`. -/
noncomputable def kappa (D : Data W) : ℕ → W → ℕ
  | 0 => fun v => if v = D.v₀ then 0 else 1
  | (k + 1) => fun v => sInf (insert (Fintype.card W)
      {i | ∃ p ∈ Lay D k, D.H.Adj p v ∧
        off D k + Rank.rankIn (Lay D k)
          (fun x => kappa D k x * (Fintype.card W + 1) + tie x) p = i})

/-- The key with its tiebreak, packed into one natural number. -/
noncomputable def packed (D : Data W) (k : ℕ) (v : W) : ℕ :=
  kappa D k v * (Fintype.card W + 1) + tie v

/-- The index `v` would get if it were in layer `k`. -/
noncomputable def idxAt (D : Data W) (k : ℕ) (v : W) : ℕ :=
  off D k + Rank.rankIn (Lay D k) (packed D k) v

/-- **The relabelling.** -/
noncomputable def idx (D : Data W) (v : W) : ℕ := idxAt D (lay D v) v

theorem kappa_succ (k : ℕ) (v : W) :
    kappa D (k + 1) v = sInf (insert (Fintype.card W)
      {i | ∃ p ∈ Lay D k, D.H.Adj p v ∧ idxAt D k p = i}) := rfl

theorem idxAt_eq_idx {k : ℕ} {p : W} (hp : p ∈ Lay D k) : idxAt D k p = idx D p := by
  rw [idx, mem_Lay.mp hp]

/-! ### The relabelling is a bijection onto a block-structured index set -/

theorem off_le_idx (v : W) : off D (lay D v) ≤ idx D v := Nat.le_add_right _ _

theorem idx_lt_off_succ (v : W) : idx D v < off D (lay D v + 1) := by
  rw [off_succ, idx, idxAt]
  exact Nat.add_lt_add_left (Rank.rankIn_lt_card (mem_Lay_self v)) _

theorem idx_lt_card (v : W) : idx D v < Fintype.card W := by
  have h1 : idx D v < off D (lay D v + 1) := idx_lt_off_succ v
  have h2 : off D (lay D v + 1) ≤ off D 4 := off_mono (Nat.succ_le_of_lt (lay_lt_four v))
  have h3 : off D 4 = Fintype.card W := off_four
  omega

theorem packed_le_of_idx_le {v w : W} (hlay : lay D v = lay D w) (h : idx D v ≤ idx D w) :
    packed D (lay D v) v ≤ packed D (lay D v) w := by
  have hrank : Rank.rankIn (Lay D (lay D v)) (packed D (lay D v)) v
      ≤ Rank.rankIn (Lay D (lay D v)) (packed D (lay D v)) w := by
    have hv : idx D v = off D (lay D v) + Rank.rankIn (Lay D (lay D v)) (packed D (lay D v)) v := rfl
    have hw : idx D w = off D (lay D v) + Rank.rankIn (Lay D (lay D v)) (packed D (lay D v)) w := by
      rw [idx, idxAt, hlay]
    omega
  exact Rank.key_le_of_rankIn_le (mem_Lay.mpr hlay.symm) hrank

/-- **The symmetry-breaking inequality.**  Within one layer, a smaller index
forces a least-parent that is no larger. -/
theorem kappa_le_of_idx_le {v w : W} (hlay : lay D v = lay D w) (h : idx D v ≤ idx D w) :
    kappa D (lay D v) v ≤ kappa D (lay D v) w :=
  Rank.fst_le_of_lex_le tie_lt (packed_le_of_idx_le hlay h)

theorem idx_injective {v w : W} (h : idx D v = idx D w) : v = w := by
  rcases lt_trichotomy (lay D v) (lay D w) with hlt | heq | hgt
  · exfalso
    have h1 : idx D v < off D (lay D v + 1) := idx_lt_off_succ v
    have h2 : off D (lay D v + 1) ≤ off D (lay D w) := off_mono hlt
    have h3 : off D (lay D w) ≤ idx D w := off_le_idx w
    omega
  · have hp : packed D (lay D v) v = packed D (lay D v) w :=
      le_antisymm (packed_le_of_idx_le heq h.le)
        (by simpa [heq] using packed_le_of_idx_le heq.symm h.ge)
    exact Rank.lex_injective tie_lt tie_injective hp
  · exfalso
    have h1 : idx D w < off D (lay D w + 1) := idx_lt_off_succ w
    have h2 : off D (lay D w + 1) ≤ off D (lay D v) := off_mono hgt
    have h3 : off D (lay D v) ≤ idx D v := off_le_idx v
    omega

/-! ### The two base-edge endpoints get indices `0` and `1` -/

theorem lay_v₀ : lay D D.v₀ = 0 := by
  refine lay_eq (mem_layer_iff.mpr ?_)
  simpa using vertEdist_eq_zero_iff.mpr (by rw [Data.e₀]; exact Sym2.mem_mk_left _ _)

theorem lay_u₀ : lay D D.u₀ = 0 := by
  refine lay_eq (mem_layer_iff.mpr ?_)
  simpa using vertEdist_eq_zero_iff.mpr (by rw [Data.e₀]; exact Sym2.mem_mk_right _ _)

theorem kappa_zero_v₀ : kappa D 0 D.v₀ = 0 := by simp [kappa]

theorem kappa_zero_u₀ : kappa D 0 D.u₀ = 1 := by simp [kappa, D.v₀_ne_u₀.symm]

theorem packed_zero_v₀_lt : packed D 0 D.v₀ < packed D 0 D.u₀ := by
  rw [packed, packed, kappa_zero_v₀, kappa_zero_u₀]
  have := tie_lt (W := W) D.v₀
  omega

theorem idx_v₀ : idx D D.v₀ = 0 := by
  classical
  have hfilter : (Lay D 0).filter (fun x => packed D 0 x < packed D 0 D.v₀) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    rcases mem_Lay_zero.mp hx with rfl | rfl
    · exact lt_irrefl _
    · exact not_lt.mpr packed_zero_v₀_lt.le
  rw [idx, lay_v₀, idxAt, off_zero, Rank.rankIn, hfilter, Finset.card_empty]

theorem idx_u₀ : idx D D.u₀ = 1 := by
  classical
  have hfilter : (Lay D 0).filter (fun x => packed D 0 x < packed D 0 D.u₀) = {D.v₀} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hlt⟩
      rcases mem_Lay_zero.mp hx with rfl | rfl
      · rfl
      · exact absurd hlt (lt_irrefl _)
    · rintro rfl
      exact ⟨mem_Lay_zero.mpr (Or.inl rfl), packed_zero_v₀_lt⟩
  rw [idx, lay_u₀, idxAt, off_zero, Rank.rankIn, hfilter, Finset.card_singleton]

/-! ### As an equivalence with `Fin (Fintype.card W)` -/

/-- The relabelling as a map into `Fin (card W)`. -/
noncomputable def toFin (D : Data W) (v : W) : Fin (Fintype.card W) := ⟨idx D v, idx_lt_card v⟩

theorem toFin_injective : Function.Injective (toFin D) := by
  intro a b h
  exact idx_injective (congrArg Fin.val h)

theorem toFin_bijective : Function.Bijective (toFin D) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨toFin_injective, by simp⟩

/-- The relabelling as an equivalence. -/
noncomputable def equivFin (E : Data W) : W ≃ Fin (Fintype.card W) :=
  Equiv.ofBijective (toFin E) (toFin_bijective (D := E))

@[simp] theorem equivFin_apply (v : W) : ((equivFin D v : Fin (Fintype.card W)) : ℕ) = idx D v :=
  rfl

end Relabel

end H34
