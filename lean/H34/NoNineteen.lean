/-
Erdős problem #934 — `¬ Realised 4 2 19`.

The load-bearing step behind the threshold convention: no
graph of maximum degree at most `4` has exactly `19` edges with every two edges
at distance at most `1`, although such graphs exist with exactly `18` and `20`
(`H34.Small.G18`, `H34.Small.C5K2`).

The proof was checked two ways before being formalised: the *claim* by
exhaustive enumeration over every vertex count, and the *proof* by an
second review run on a different model family.  Everything here is finite counting; there
is no `native_decide`, no axiom and no certificate.

THE ONE PRIMITIVE.  `sp A B = ∑_{v ∈ A} |N(v) ∩ B|` counts ordered adjacent pairs
from `A` to `B`.  Stating the argument in terms of `sp` rather than of edge sets
is what keeps it short: `sp` is symmetric (`sp_comm`, a bipartite double count),
it splits along a partition of the vertex type, and `2m` is `∑ degrees`.  No
lemma below has to manipulate `Sym2`.
-/
import H34.Small

set_option linter.unusedSectionVars false

namespace H34

namespace NoNineteen

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The linking condition

`Tight G 2` says `edgeEdist < 2`; `edgeEdist` is the minimum of the four endpoint
distances, and `edist ≤ 1` means "equal or adjacent".  This is the converse of
`Small.tight_two_of`, and the only place `edist` appears. -/

/-- Every two edges have an endpoint pair that is equal or adjacent. -/
def Link (G : SimpleGraph V) : Prop :=
  ∀ {a b c d : V}, G.Adj a b → G.Adj c d →
    a = c ∨ G.Adj a c ∨ a = d ∨ G.Adj a d ∨ b = c ∨ G.Adj b c ∨ b = d ∨ G.Adj b d

theorem eq_or_adj_of_edist_le_one {x y : V} (h : G.edist x y ≤ 1) : x = y ∨ G.Adj x y := by
  rcases lt_or_eq_of_le h with h1 | h1
  · exact Or.inl (SimpleGraph.edist_eq_zero_iff.mp (ENat.lt_one_iff_eq_zero.mp h1))
  · exact Or.inr (SimpleGraph.edist_eq_one_iff_adj.mp h1)

theorem link_of_tight (ht : Tight G 2) : Link G := by
  intro a b c d hab hcd
  have h := ht s(a, b) hab s(c, d) hcd
  rw [edgeEdist_eq_min_four] at h
  have h2 : min (min (G.edist a c) (G.edist a d)) (min (G.edist b c) (G.edist b d)) ≤ 1 := by
    have h3 := enat_le_of_lt_natCast h (m := 1) (by norm_num)
    simpa using h3
  rcases min_le_iff.mp h2 with h3 | h3 <;> rcases min_le_iff.mp h3 with h4 | h4 <;>
    rcases eq_or_adj_of_edist_le_one h4 with h5 | h5
  · exact Or.inl h5
  · exact Or.inr (Or.inl h5)
  · exact Or.inr (Or.inr (Or.inl h5))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))))

/-- The form used everywhere below: two *disjoint* edges have adjacent endpoints. -/
theorem Link.cross (hL : Link G) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d := by
  rcases hL hab hcd with h | h | h | h | h | h | h | h
  · exact absurd h h1
  · exact Or.inl h
  · exact absurd h h2
  · exact Or.inr (Or.inl h)
  · exact absurd h h3
  · exact Or.inr (Or.inr (Or.inl h))
  · exact absurd h h4
  · exact Or.inr (Or.inr (Or.inr h))

/-! ### `sp`: ordered adjacent pairs between two vertex sets -/

/-- The number of ordered pairs `(v, w)` with `v ∈ A`, `w ∈ B` and `G.Adj v w`. -/
def sp (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ v ∈ A, (B.filter (fun w => G.Adj v w)).card

theorem sp_comm (A B : Finset V) : sp G A B = sp G B A := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun v w => G.Adj v w) (s := A) (t := B)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  unfold sp
  rw [h]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  exact Finset.filter_congr fun v _ => by simp [SimpleGraph.adj_comm]

theorem sp_mono_right {A B B' : Finset V} (h : B ⊆ B') : sp G A B ≤ sp G A B' :=
  Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem sp_mono_left {A A' B : Finset V} (h : A ⊆ A') : sp G A B ≤ sp G A' B :=
  Finset.sum_le_sum_of_subset h

theorem card_filter_eq (v : V) (B : Finset V) :
    (B.filter (fun w => G.Adj v w)).card = (G.neighborFinset v ∩ B).card := by
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset, and_comm]

theorem degree_eq_card_filter_univ (v : V) :
    G.degree v = ((univ : Finset V).filter (fun w => G.Adj v w)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- Splitting the degree sum along a partition of the vertex type. -/
theorem sum_degree_eq_sp_add (A B : Finset V) :
    ∑ v ∈ A, G.degree v = sp G A B + sp G A Bᶜ := by
  unfold sp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [degree_eq_card_filter_univ v,
    show (univ : Finset V) = B ∪ Bᶜ from (Finset.union_compl B).symm,
    Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter disjoint_compl_right)]

theorem sp_le_sum_degree (A B : Finset V) : sp G A B ≤ ∑ v ∈ A, G.degree v := by
  refine Finset.sum_le_sum fun v _ => ?_
  rw [degree_eq_card_filter_univ v]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))

/-- `sp` at a singleton is the number of neighbours inside `B`. -/
theorem sp_singleton (v : V) (B : Finset V) :
    sp G {v} B = (G.neighborFinset v ∩ B).card := by
  rw [sp, Finset.sum_singleton, card_filter_eq]

theorem sp_pair {u v : V} (h : u ≠ v) (B : Finset V) :
    sp G {u, v} B = (G.neighborFinset u ∩ B).card + (G.neighborFinset v ∩ B).card := by
  rw [sp, Finset.sum_pair h, card_filter_eq, card_filter_eq]

/-! ### Lemma 1: the local bound

For every edge `uv`, `N[u] ∪ N[v]` covers all edges, and counting degrees over it
forces it to have at least `7` vertices. -/

theorem seven_le_card_union (hd : ∀ w, G.degree w ≤ 4) (hL : Link G)
    (hm : (∑ w, G.degree w) = 38) {u v : V} (huv : G.Adj u v) :
    7 ≤ (G.neighborFinset u ∪ G.neighborFinset v).card := by
  classical
  set C : Finset V := G.neighborFinset u ∪ G.neighborFinset v with hCdef
  have hvC : v ∈ C := Finset.mem_union_left _ (by simpa using huv)
  have huC : u ∈ C := Finset.mem_union_right _ (by simpa using huv.symm)
  have hNu : G.neighborFinset u ⊆ C := Finset.subset_union_left
  have hNv : G.neighborFinset v ⊆ C := Finset.subset_union_right
  -- (1) no edge lies outside `C`
  have hout : sp G Cᶜ Cᶜ = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w' hw' hadj
    have hwC : w ∉ C := by simpa using hw
    have hw'C : w' ∉ C := by simpa using (Finset.mem_compl.mp hw')
    have hne1 : w ≠ u := fun h => hwC (h ▸ huC)
    have hne2 : w ≠ v := fun h => hwC (h ▸ hvC)
    have hne3 : w' ≠ u := fun h => hw'C (h ▸ huC)
    have hne4 : w' ≠ v := fun h => hw'C (h ▸ hvC)
    rcases hL.cross hadj huv hne1 hne2 hne3 hne4 with h | h | h | h
    · exact hwC (hNu (by simpa using h.symm))
    · exact hwC (hNv (by simpa using h.symm))
    · exact hw'C (hNu (by simpa using h.symm))
    · exact hw'C (hNv (by simpa using h.symm))
  -- (2) the two degree sums
  have hC : ∑ w ∈ C, G.degree w = sp G C C + sp G C Cᶜ := sum_degree_eq_sp_add C C
  have hCc : ∑ w ∈ Cᶜ, G.degree w = sp G Cᶜ C + sp G Cᶜ Cᶜ := sum_degree_eq_sp_add Cᶜ C
  have htot : ∑ w ∈ C, G.degree w + ∑ w ∈ Cᶜ, G.degree w = 38 := by
    rw [Finset.sum_add_sum_compl, hm]
  have hsym : sp G Cᶜ C = sp G C Cᶜ := sp_comm _ _
  -- (3) lower bound on `sp C C`
  have hpair : ({u, v} : Finset V) ⊆ C := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact huC
    · rw [Finset.mem_singleton] at hw; exact hw ▸ hvC
  have hune : u ≠ v := G.ne_of_adj huv
  have hsplitC : sp G (C \ {u, v}) C + sp G ({u, v} : Finset V) C = sp G C C :=
    Finset.sum_sdiff hpair
  have huvC : sp G ({u, v} : Finset V) C = G.degree u + G.degree v := by
    rw [sp_pair hune, Finset.inter_eq_left.mpr hNu, Finset.inter_eq_left.mpr hNv,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
  have hlow : sp G ({u, v} : Finset V) (C \ {u, v}) + 2 = G.degree u + G.degree v := by
    rw [sp_pair hune]
    have h1 : G.neighborFinset u ∩ (C \ {u, v}) = G.neighborFinset u \ {v} := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, fun hw => h3 (Or.inr hw)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, hNu (by simpa using h1), ?_⟩
        rintro (rfl | hw)
        · exact G.irrefl h1
        · exact h2 hw
    have h2 : G.neighborFinset v ∩ (C \ {u, v}) = G.neighborFinset v \ {u} := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, fun hw => h3 (Or.inl hw)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, hNv (by simpa using h1), ?_⟩
        rintro (rfl | hw)
        · exact h2 rfl
        · exact G.irrefl (hw ▸ h1)
    rw [h1, h2, Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem (by simpa using huv), Finset.card_erase_of_mem (by simpa using huv.symm),
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have hdu : 1 ≤ G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, by simpa using huv⟩
    have hdv : 1 ≤ G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, by simpa using huv.symm⟩
    omega
  have hlow2 : sp G (C \ {u, v}) C ≥ sp G (C \ {u, v}) ({u, v} : Finset V) :=
    sp_mono_right (by intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
                      · exact huC
                      · rw [Finset.mem_singleton] at hw; exact hw ▸ hvC)
  have hlow3 : sp G (C \ {u, v}) ({u, v} : Finset V) = sp G ({u, v} : Finset V) (C \ {u, v}) :=
    sp_comm _ _
  -- (4) upper bound on the degree sum over `C`
  have hpaircard : ({u, v} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hune), Finset.card_singleton]
  have hLcard : (C \ ({u, v} : Finset V)).card + 2 = C.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair, hpaircard]
    have : 2 ≤ C.card := hpaircard ▸ Finset.card_le_card hpair
    omega
  have hupper : ∑ w ∈ C, G.degree w
      ≤ G.degree u + G.degree v + 4 * (C \ ({u, v} : Finset V)).card := by
    have hsplit : ∑ w ∈ C \ ({u, v} : Finset V), G.degree w + ∑ w ∈ ({u, v} : Finset V), G.degree w
        = ∑ w ∈ C, G.degree w := Finset.sum_sdiff hpair
    have h1 : ∑ w ∈ ({u, v} : Finset V), G.degree w = G.degree u + G.degree v :=
      Finset.sum_pair hune
    have h2 : ∑ w ∈ C \ ({u, v} : Finset V), G.degree w ≤ 4 * (C \ ({u, v} : Finset V)).card := by
      calc ∑ w ∈ C \ ({u, v} : Finset V), G.degree w ≤ ∑ _w ∈ C \ ({u, v} : Finset V), 4 :=
            Finset.sum_le_sum fun w _ => hd w
        _ = 4 * (C \ ({u, v} : Finset V)).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  omega

theorem seven_le_degree_add (hd : ∀ w, G.degree w ≤ 4) (hL : Link G)
    (hm : (∑ w, G.degree w) = 38) {u v : V} (huv : G.Adj u v) :
    7 ≤ G.degree u + G.degree v := by
  have h1 := seven_le_card_union hd hL hm huv
  have h2 : (G.neighborFinset u ∪ G.neighborFinset v).card
      ≤ (G.neighborFinset u).card + (G.neighborFinset v).card := Finset.card_union_le _ _
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h2
  omega

/-! ### The degree classes -/

theorem exists_adj_of_degree_pos {v : V} (h : 0 < G.degree v) : ∃ w, G.Adj v w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h
  exact ⟨w, by simpa using hw⟩

theorem degree_cases (hd : ∀ w, G.degree w ≤ 4) (hL : Link G) (hm : (∑ w, G.degree w) = 38)
    (v : V) : G.degree v = 0 ∨ G.degree v = 3 ∨ G.degree v = 4 := by
  rcases Nat.eq_zero_or_pos (G.degree v) with h | h
  · exact Or.inl h
  · obtain ⟨w, hw⟩ := exists_adj_of_degree_pos h
    have h7 := seven_le_degree_add hd hL hm hw
    have := hd v
    have := hd w
    omega

theorem not_adj_of_degree_three (hd : ∀ w, G.degree w ≤ 4) (hL : Link G)
    (hm : (∑ w, G.degree w) = 38) {u v : V} (hu : G.degree u = 3) (hv : G.degree v = 3) :
    ¬ G.Adj u v := by
  intro huv
  have := seven_le_degree_add hd hL hm huv
  omega

/-- The degree-`3` vertices. -/
def D3 (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V := univ.filter (fun v => G.degree v = 3)

/-- The degree-`4` vertices. -/
def D4 (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V := univ.filter (fun v => G.degree v = 4)

theorem mem_D3 {v : V} : v ∈ D3 G ↔ G.degree v = 3 := by simp [D3]

theorem mem_D4 {v : V} : v ∈ D4 G ↔ G.degree v = 4 := by simp [D4]

theorem handshake (hd : ∀ w, G.degree w ≤ 4) (hL : Link G) (hm : (∑ w, G.degree w) = 38) :
    3 * (D3 G).card + 4 * (D4 G).card = 38 := by
  have key : ∀ v : V, G.degree v
      = 3 * (if G.degree v = 3 then 1 else 0) + 4 * (if G.degree v = 4 then 1 else 0) := by
    intro v
    rcases degree_cases hd hL hm v with h | h | h <;> simp [h]
  calc 3 * (D3 G).card + 4 * (D4 G).card
      = 3 * ∑ v : V, (if G.degree v = 3 then 1 else 0)
        + 4 * ∑ v : V, (if G.degree v = 4 then 1 else 0) := by
        rw [Finset.sum_boole, Finset.sum_boole]
        simp [D3, D4]
    _ = ∑ v : V, G.degree v := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact (Finset.sum_congr rfl fun v _ => key v).symm
    _ = 38 := hm

/-- Neighbours have positive degree, so they lie in `D3 ∪ D4`. -/
theorem sp_D3_add_sp_D4 (hd : ∀ w, G.degree w ≤ 4) (hL : Link G) (hm : (∑ w, G.degree w) = 38)
    (A : Finset V) : ∑ v ∈ A, G.degree v = sp G A (D3 G) + sp G A (D4 G) := by
  rw [sum_degree_eq_sp_add A (D3 G)]
  congr 1
  unfold sp
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_compl, mem_D3, mem_D4]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have hpos : 0 < G.degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, by simpa using h2.symm⟩
    rcases degree_cases hd hL hm w with h | h | h
    · omega
    · exact absurd h h1
    · exact h
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

theorem sp_eq_sum_inter (A B : Finset V) :
    sp G A B = ∑ v ∈ A, (G.neighborFinset v ∩ B).card :=
  Finset.sum_congr rfl fun v _ => card_filter_eq v B

theorem sum_degree_D3 : ∑ v ∈ D3 G, G.degree v = 3 * (D3 G).card := by
  rw [Finset.sum_congr rfl fun v hv => mem_D3.mp hv, Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_degree_D4 : ∑ v ∈ D4 G, G.degree v = 4 * (D4 G).card := by
  rw [Finset.sum_congr rfl fun v hv => mem_D4.mp hv, Finset.sum_const, smul_eq_mul, mul_comm]

/-- `D₃` is independent. -/
theorem sp_D3_D3 (hd : ∀ w, G.degree w ≤ 4) (hL : Link G) (hm : (∑ w, G.degree w) = 38) :
    sp G (D3 G) (D3 G) = 0 := by
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hadj
  exact not_adj_of_degree_three hd hL hm (mem_D3.mp hv) (mem_D3.mp hw) hadj

theorem sum_le_of_forall_le {Z : Finset V} (f : V → ℕ) {b : ℕ} (h : ∀ w ∈ Z, f w ≤ b) :
    ∑ w ∈ Z, f w ≤ Z.card * b := by
  calc ∑ w ∈ Z, f w ≤ ∑ _w ∈ Z, b := Finset.sum_le_sum h
    _ = Z.card * b := by rw [Finset.sum_const, smul_eq_mul]

/-- Splitting a sum over `Z` around one vertex and its neighbourhood. -/
theorem sum_le_split {Z S : Finset V} (f : V → ℕ) {z : V} (hz : z ∈ Z) (hS : S ⊆ Z.erase z)
    {b c : ℕ} (hb : ∀ w ∈ S, f w ≤ b) (hc : ∀ w ∈ Z, f w ≤ c) :
    ∑ w ∈ Z, f w ≤ f z + S.card * b + ((Z.erase z).card - S.card) * c := by
  have h1 : ∑ w ∈ Z, f w = f z + ∑ w ∈ Z.erase z, f w := (Finset.add_sum_erase _ _ hz).symm
  have h2 : ∑ w ∈ (Z.erase z) \ S, f w + ∑ w ∈ S, f w = ∑ w ∈ Z.erase z, f w :=
    Finset.sum_sdiff hS
  have h3 : ∑ w ∈ S, f w ≤ S.card * b := sum_le_of_forall_le f hb
  have h4 : ∑ w ∈ (Z.erase z) \ S, f w ≤ ((Z.erase z) \ S).card * c :=
    sum_le_of_forall_le f fun w hw =>
      hc w (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw).1)
  have h5 : ((Z.erase z) \ S).card + S.card = (Z.erase z).card :=
    Finset.card_sdiff_add_card_eq_card hS
  have h6 : ((Z.erase z) \ S).card * c ≤ ((Z.erase z).card - S.card) * c := by
    refine Nat.mul_le_mul_right _ ?_
    omega
  omega

/-! ### `n₃ = 10` -/

theorem not_ten (hd : ∀ w, G.degree w ≤ 4) (hL : Link G) (hm : (∑ w, G.degree w) = 38)
    (h10 : (D3 G).card = 10) : False := by
  have hh := handshake hd hL hm
  have h1 : ∑ v ∈ D3 G, G.degree v = sp G (D3 G) (D3 G) + sp G (D3 G) (D4 G) :=
    sp_D3_add_sp_D4 hd hL hm _
  have h2 : sp G (D3 G) (D4 G) = sp G (D4 G) (D3 G) := sp_comm _ _
  have h3 : sp G (D4 G) (D3 G) ≤ ∑ v ∈ D4 G, G.degree v := sp_le_sum_degree _ _
  have h4 := sum_degree_D3 (G := G)
  have h5 := sum_degree_D4 (G := G)
  have h6 := sp_D3_D3 hd hL hm
  omega

/-! ### `n₃ = 6` -/

theorem key_six (hd : ∀ w, G.degree w ≤ 4) (hL : Link G) (hm : (∑ w, G.degree w) = 38)
    (h6 : (D3 G).card = 6) {t : V} (ht : t ∈ D4 G) :
    (G.neighborFinset t ∩ D3 G).card ≤ 3 := by
  by_contra hcon
  push_neg at hcon
  have hdt : G.degree t = 4 := mem_D4.mp ht
  -- a `D₃`-neighbour
  obtain ⟨x, hx⟩ : (G.neighborFinset t ∩ D3 G).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_inter] at hx
  have hxt : G.Adj t x := by simpa using hx.1
  have hxD3 : G.degree x = 3 := mem_D3.mp hx.2
  -- a `D₃`-non-neighbour
  have hnsub : ¬ (D3 G ⊆ G.neighborFinset t) := by
    intro hsub
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdt, h6] at this
    omega
  obtain ⟨y, hy, hyn⟩ := Finset.not_subset.mp hnsub
  have hyD3 : G.degree y = 3 := mem_D3.mp hy
  have hty : ¬ G.Adj t y := fun h => hyn (by simpa using h)
  have hxy : x ≠ y := fun h => hty (h ▸ hxt)
  -- `N(y) ⊄ N(x)`, because `t` separates them
  have hnsub2 : ¬ (G.neighborFinset y ⊆ G.neighborFinset x) := by
    intro hsub
    have hcard : (G.neighborFinset y).card = (G.neighborFinset x).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
        hxD3, hyD3]
    have heq : G.neighborFinset y = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : t ∈ G.neighborFinset y := by rw [heq]; simpa using hxt.symm
    have hadj : G.Adj y t := by simpa using hmem
    exact hty hadj.symm
  obtain ⟨s, hs, hsn⟩ := Finset.not_subset.mp hnsub2
  have hys : G.Adj y s := by simpa using hs
  have hxs : ¬ G.Adj x s := fun h => hsn (by simpa using h)
  -- `t` and `s` are forced to be adjacent
  have hne1 : x ≠ y := hxy
  have hne2' : x ≠ s := by
    intro h
    exact not_adj_of_degree_three hd hL hm hyD3 hxD3 (h ▸ hys)
  have hne3 : t ≠ y := by
    intro h
    rw [h, hyD3] at hdt
    omega
  have hne4 : t ≠ s := fun h => hty (h ▸ hys.symm)
  have hts : G.Adj t s := by
    rcases hL.cross hxt.symm hys hne1 hne2' hne3 hne4 with h | h | h | h
    · exact absurd h (not_adj_of_degree_three hd hL hm hxD3 hyD3)
    · exact absurd h hxs
    · exact absurd h hty
    · exact h
  -- `s` has degree `4`, so it is not one of the `D₃`-neighbours counted
  have hsD4 : s ∉ D3 G := by
    intro hsD3
    exact not_adj_of_degree_three hd hL hm hyD3 (mem_D3.mp hsD3) hys
  have hsub : G.neighborFinset t ∩ D3 G ⊆ (G.neighborFinset t).erase s := by
    intro w hw
    rw [Finset.mem_inter] at hw
    refine Finset.mem_erase.mpr ⟨fun h => hsD4 (h ▸ hw.2), hw.1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simpa using hts),
    SimpleGraph.card_neighborFinset_eq_degree, hdt] at this
  omega

theorem not_six (hd : ∀ w, G.degree w ≤ 4) (hL : Link G) (hm : (∑ w, G.degree w) = 38)
    (h6 : (D3 G).card = 6) : False := by
  have hh := handshake hd hL hm
  have h1 : ∑ v ∈ D3 G, G.degree v = sp G (D3 G) (D3 G) + sp G (D3 G) (D4 G) :=
    sp_D3_add_sp_D4 hd hL hm _
  have h2 : sp G (D3 G) (D4 G) = sp G (D4 G) (D3 G) := sp_comm _ _
  have h3 : sp G (D4 G) (D3 G) ≤ (D4 G).card * 3 := by
    rw [sp_eq_sum_inter]
    exact sum_le_of_forall_le _ fun t ht => key_six hd hL hm h6 ht
  have h4 := sum_degree_D3 (G := G)
  have h5 := sp_D3_D3 hd hL hm
  omega

theorem sp_union_right {A B C : Finset V} (h : Disjoint B C) :
    sp G A (B ∪ C) = sp G A B + sp G A C := by
  unfold sp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

/-! ### `n₃ = 2` -/

theorem not_two (hd : ∀ w, G.degree w ≤ 4) (hL : Link G) (hm : (∑ w, G.degree w) = 38)
    (h2 : (D3 G).card = 2) : False := by
  classical
  have hh := handshake hd hL hm
  have hn4 : (D4 G).card = 8 := by omega
  obtain ⟨x, y, hxy, hD3⟩ := Finset.card_eq_two.mp h2
  have hxD3 : x ∈ D3 G := by rw [hD3]; exact Finset.mem_insert_self _ _
  have hyD3 : y ∈ D3 G := by rw [hD3]; simp
  have hdx : G.degree x = 3 := mem_D3.mp hxD3
  have hdy : G.degree y = 3 := mem_D3.mp hyD3
  have hnadj : ¬ G.Adj x y := not_adj_of_degree_three hd hL hm hdx hdy
  set L1 : Finset V := G.neighborFinset x ∪ G.neighborFinset y with hL1def
  set W : Finset V := G.neighborFinset x ∩ G.neighborFinset y with hWdef
  set Z : Finset V := D4 G \ L1 with hZdef
  set k : ℕ := W.card with hkdef
  have hNx : G.neighborFinset x ⊆ L1 := Finset.subset_union_left
  have hNy : G.neighborFinset y ⊆ L1 := Finset.subset_union_right
  -- every vertex of `L₁` has degree `4`
  have hL1D4 : L1 ⊆ D4 G := by
    intro w hw
    rw [mem_D4]
    have hadj : G.Adj x w ∨ G.Adj y w := by
      rcases Finset.mem_union.mp hw with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
    have hpos : 0 < G.degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      rcases hadj with h | h
      · exact Finset.card_pos.mpr ⟨x, by simpa using h.symm⟩
      · exact Finset.card_pos.mpr ⟨y, by simpa using h.symm⟩
    rcases degree_cases hd hL hm w with h | h | h
    · omega
    · exfalso
      have hmem : w ∈ D3 G := mem_D3.mpr h
      rw [hD3] at hmem
      rcases Finset.mem_insert.mp hmem with rfl | hw'
      · rcases hadj with h' | h'
        · exact G.irrefl h'
        · exact hnadj h'.symm
      · rw [Finset.mem_singleton] at hw'
        subst hw'
        rcases hadj with h' | h'
        · exact hnadj h'
        · exact G.irrefl h'
    · exact h
  have hZD4 : Z ⊆ D4 G := Finset.sdiff_subset
  have hZnotL1 : ∀ z ∈ Z, z ∉ L1 := fun z hz => (Finset.mem_sdiff.mp hz).2
  have hZx : ∀ z ∈ Z, ¬ G.Adj z x := by
    intro z hz h
    exact hZnotL1 z hz (hNx (by simpa using h.symm))
  have hZy : ∀ z ∈ Z, ¬ G.Adj z y := by
    intro z hz h
    exact hZnotL1 z hz (hNy (by simpa using h.symm))
  -- cardinalities
  have hcard6 : L1.card + k = 6 := by
    have hu := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hdx, hdy] at hu
    omega
  have hZcard : Z.card + L1.card = 8 := by
    rw [hZdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hL1D4, hn4]
    have : L1.card ≤ (D4 G).card := Finset.card_le_card hL1D4
    omega
  have hk3 : k ≤ 3 := by
    have hle : W.card ≤ (G.neighborFinset x).card := Finset.card_le_card Finset.inter_subset_left
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdx] at hle
    omega
  -- `D₄` is `L₁ ⊔ Z`
  have hdisj : Disjoint L1 Z := Finset.disjoint_sdiff
  have hD4split : D4 G = L1 ∪ Z := (Finset.union_sdiff_of_subset hL1D4).symm
  -- degree sums
  have hsumZ : ∑ v ∈ Z, G.degree v = 4 * Z.card := by
    rw [Finset.sum_congr rfl fun v hv => mem_D4.mp (hZD4 hv), Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hsumL1 : ∑ v ∈ L1, G.degree v = 4 * L1.card := by
    rw [Finset.sum_congr rfl fun v hv => mem_D4.mp (hL1D4 hv), Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hspZD3 : sp G Z (D3 G) = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hadj
    rw [hD3] at hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hZx z hz hadj
    · rw [Finset.mem_singleton] at hw'
      exact hZy z hz (hw' ▸ hadj)
  have hspL1D3 : sp G L1 (D3 G) = 6 := by
    rw [sp_comm, hD3, sp_pair hxy, Finset.inter_eq_left.mpr hNx, Finset.inter_eq_left.mpr hNy,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hdx, hdy]
  have e1 : 4 * Z.card = sp G Z L1 + sp G Z Z := by
    have h := sp_D3_add_sp_D4 hd hL hm Z
    rw [hsumZ, hspZD3, hD4split, sp_union_right hdisj] at h
    omega
  have e2 : 4 * L1.card = 6 + sp G L1 L1 + sp G Z L1 := by
    have h := sp_D3_add_sp_D4 hd hL hm L1
    rw [hsumL1, hspL1D3, hD4split, sp_union_right hdisj] at h
    have hsym : sp G L1 Z = sp G Z L1 := sp_comm _ _
    omega
  -- forced edges between the two differences
  have hforced : ∀ r ∈ G.neighborFinset x \ G.neighborFinset y,
      ∀ s ∈ G.neighborFinset y \ G.neighborFinset x, G.Adj r s := by
    intro r hr s hs
    rw [Finset.mem_sdiff] at hr hs
    have hxr : G.Adj x r := by simpa using hr.1
    have hys : G.Adj y s := by simpa using hs.1
    have hry : ¬ G.Adj y r := fun h => hr.2 (by simpa using h)
    have hsx : ¬ G.Adj x s := fun h => hs.2 (by simpa using h)
    have hne2 : x ≠ s := fun h => hnadj (h ▸ hys).symm
    have hne3 : r ≠ y := fun h => hnadj (h ▸ hxr)
    have hne4 : r ≠ s := fun h => hry (h ▸ hys)
    rcases hL.cross hxr hys hxy hne2 hne3 hne4 with h | h | h | h
    · exact absurd h hnadj
    · exact absurd h hsx
    · exact absurd h.symm hry
    · exact h
  -- the lower bound on `sp L₁ L₁`
  have hAcard : (G.neighborFinset x \ G.neighborFinset y).card + k = 3 := by
    rw [Finset.card_sdiff, hkdef, hWdef]
    have h1 : (G.neighborFinset y ∩ G.neighborFinset x).card
        = (G.neighborFinset x ∩ G.neighborFinset y).card := by rw [Finset.inter_comm]
    have h2 : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ (G.neighborFinset x).card :=
      Finset.card_le_card Finset.inter_subset_left
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdx] at h2 ⊢
    omega
  have hBcard : (G.neighborFinset y \ G.neighborFinset x).card + k = 3 := by
    rw [Finset.card_sdiff, hkdef, hWdef]
    have h2 : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ (G.neighborFinset y).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdy] at h2 ⊢
    omega
  have hF2 : 2 * ((3 - k) * (3 - k)) ≤ sp G L1 L1 := by
    set A' : Finset V := G.neighborFinset x \ G.neighborFinset y with hA'def
    set B' : Finset V := G.neighborFinset y \ G.neighborFinset x with hB'def
    have hA'L1 : A' ⊆ L1 := fun w hw => hNx (Finset.mem_sdiff.mp hw).1
    have hB'L1 : B' ⊆ L1 := fun w hw => hNy (Finset.mem_sdiff.mp hw).1
    have hA'B' : Disjoint A' B' := by
      rw [Finset.disjoint_left]
      intro w hw hw'
      exact (Finset.mem_sdiff.mp hw').2 (Finset.mem_sdiff.mp hw).1
    have hunion : A' ∪ B' ⊆ L1 := Finset.union_subset hA'L1 hB'L1
    have hlow1 : ∀ r ∈ A', B'.card ≤ (G.neighborFinset r ∩ L1).card := by
      intro r hr
      refine Finset.card_le_card fun w hw => Finset.mem_inter.mpr ⟨?_, hB'L1 hw⟩
      simpa using hforced r hr w hw
    have hlow2 : ∀ s ∈ B', A'.card ≤ (G.neighborFinset s ∩ L1).card := by
      intro s hs
      refine Finset.card_le_card fun w hw => Finset.mem_inter.mpr ⟨?_, hA'L1 hw⟩
      simpa using (hforced w hw s hs).symm
    have hstep : ∑ w ∈ A' ∪ B', (G.neighborFinset w ∩ L1).card ≤ sp G L1 L1 := by
      rw [sp_eq_sum_inter]
      exact Finset.sum_le_sum_of_subset hunion
    rw [Finset.sum_union hA'B'] at hstep
    have hA1 : A'.card * B'.card ≤ ∑ w ∈ A', (G.neighborFinset w ∩ L1).card := by
      calc A'.card * B'.card = ∑ _w ∈ A', B'.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hlow1
    have hB1 : B'.card * A'.card ≤ ∑ w ∈ B', (G.neighborFinset w ∩ L1).card := by
      calc B'.card * A'.card = ∑ _w ∈ B', A'.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hlow2
    have hAc : A'.card = 3 - k := by omega
    have hBc : B'.card = 3 - k := by omega
    rw [hAc, hBc] at hA1 hB1
    omega
  -- Lemma 3
  have hlemma3 : ∀ z ∈ Z, ∀ z' ∈ Z, G.Adj z z' →
      L1.card ≤ (G.neighborFinset z ∩ L1).card + (G.neighborFinset z' ∩ L1).card := by
    intro z hz z' hz' hadj
    have hsub : L1 ⊆ (G.neighborFinset z ∩ L1) ∪ (G.neighborFinset z' ∩ L1) := by
      intro p hp
      have hpx : G.Adj x p ∨ G.Adj y p := by
        rcases Finset.mem_union.mp hp with h | h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (by simpa using h)
      have hzx : z ≠ x := by
        intro h
        have := mem_D4.mp (hZD4 hz)
        rw [h, hdx] at this
        omega
      have hzy : z ≠ y := by
        intro h
        have := mem_D4.mp (hZD4 hz)
        rw [h, hdy] at this
        omega
      have hz'x : z' ≠ x := by
        intro h
        have := mem_D4.mp (hZD4 hz')
        rw [h, hdx] at this
        omega
      have hz'y : z' ≠ y := by
        intro h
        have := mem_D4.mp (hZD4 hz')
        rw [h, hdy] at this
        omega
      have hzp : z ≠ p := fun h => hZnotL1 z hz (h ▸ hp)
      have hz'p : z' ≠ p := fun h => hZnotL1 z' hz' (h ▸ hp)
      have key : G.Adj z p ∨ G.Adj z' p := by
        rcases hpx with h | h
        · rcases hL.cross hadj h hzx hzp hz'x hz'p with h' | h' | h' | h'
          · exact absurd h' (hZx z hz)
          · exact Or.inl h'
          · exact absurd h' (hZx z' hz')
          · exact Or.inr h'
        · rcases hL.cross hadj h hzy hzp hz'y hz'p with h' | h' | h' | h'
          · exact absurd h' (hZy z hz)
          · exact Or.inl h'
          · exact absurd h' (hZy z' hz')
          · exact Or.inr h'
      rcases key with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨by simpa using h, hp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨by simpa using h, hp⟩)
    calc L1.card ≤ ((G.neighborFinset z ∩ L1) ∪ (G.neighborFinset z' ∩ L1)).card :=
          Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
  -- degree of a `Z`-vertex splits between `L₁` and `Z`
  have hdeg_split : ∀ z ∈ Z,
      (G.neighborFinset z ∩ L1).card + (G.neighborFinset z ∩ Z).card = 4 := by
    intro z hz
    have hNsub : G.neighborFinset z ⊆ D4 G := by
      intro w hw
      have hadj : G.Adj z w := by simpa using hw
      rw [mem_D4]
      have hpos : 0 < G.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, by simpa using hadj.symm⟩
      rcases degree_cases hd hL hm w with h | h | h
      · omega
      · exfalso
        have hmem : w ∈ D3 G := mem_D3.mpr h
        rw [hD3] at hmem
        rcases Finset.mem_insert.mp hmem with rfl | hw'
        · exact hZx z hz hadj
        · rw [Finset.mem_singleton] at hw'
          exact hZy z hz (hw' ▸ hadj)
      · exact h
    have hsplit : (G.neighborFinset z ∩ L1) ∪ (G.neighborFinset z ∩ Z) = G.neighborFinset z := by
      rw [← Finset.inter_union_distrib_left, ← hD4split, Finset.inter_eq_left.mpr hNsub]
    have hdj : Disjoint (G.neighborFinset z ∩ L1) (G.neighborFinset z ∩ Z) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)
    have := Finset.card_union_of_disjoint hdj
    rw [hsplit, SimpleGraph.card_neighborFinset_eq_degree, mem_D4.mp (hZD4 hz)] at this
    omega
  have hdz_le : ∀ z ∈ Z, (G.neighborFinset z ∩ Z).card + 1 ≤ Z.card := by
    intro z hz
    have hsub : G.neighborFinset z ∩ Z ⊆ Z.erase z := by
      intro w hw
      rw [Finset.mem_inter] at hw
      have hadj : G.Adj z w := by simpa using hw.1
      exact Finset.mem_erase.mpr ⟨fun h => G.irrefl (h ▸ hadj), hw.2⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_of_mem hz
    have h3 : 1 ≤ Z.card := Finset.card_pos.mpr ⟨z, hz⟩
    omega
  have hD_eq : sp G Z Z = ∑ z ∈ Z, (G.neighborFinset z ∩ Z).card := sp_eq_sum_inter Z Z
  -- the four values of `k`
  have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  -- a `Z`-vertex of large `Z`-degree bounds the total
  have hbig : ∀ z₀ ∈ Z, ∀ b : ℕ, (∀ z' ∈ G.neighborFinset z₀ ∩ Z,
        (G.neighborFinset z' ∩ Z).card ≤ b) →
      sp G Z Z ≤ (G.neighborFinset z₀ ∩ Z).card
        + (G.neighborFinset z₀ ∩ Z).card * b
        + (Z.card - 1 - (G.neighborFinset z₀ ∩ Z).card) * (Z.card - 1) := by
    intro z₀ hz₀ b hb
    rw [hD_eq]
    have hsub : G.neighborFinset z₀ ∩ Z ⊆ Z.erase z₀ := by
      intro w hw
      rw [Finset.mem_inter] at hw
      have hadj : G.Adj z₀ w := by simpa using hw.1
      exact Finset.mem_erase.mpr ⟨fun h => G.irrefl (h ▸ hadj), hw.2⟩
    have hc : ∀ w ∈ Z, (G.neighborFinset w ∩ Z).card ≤ Z.card - 1 := by
      intro w hw
      have := hdz_le w hw
      omega
    have := sum_le_split (fun w => (G.neighborFinset w ∩ Z).card) hz₀ hsub hb hc
    have herase : (Z.erase z₀).card = Z.card - 1 := Finset.card_erase_of_mem hz₀
    rw [herase] at this
    exact this
  -- all `Z`-degrees are at least the average
  have hsmall : ∀ z₀ ∈ Z, ∀ c : ℕ, (∀ w ∈ Z, (G.neighborFinset w ∩ Z).card ≤ c) →
      sp G Z Z ≤ (G.neighborFinset z₀ ∩ Z).card + (Z.card - 1) * c := by
    intro z₀ hz₀ c hc
    rw [hD_eq]
    have hemp : (∅ : Finset V) ⊆ Z.erase z₀ := Finset.empty_subset _
    have hsplit := sum_le_split (fun w => (G.neighborFinset w ∩ Z).card) hz₀ hemp
      (b := 0) (fun w hw => absurd hw (Finset.notMem_empty w)) hc
    have herase : (Z.erase z₀).card = Z.card - 1 := Finset.card_erase_of_mem hz₀
    rw [herase] at hsplit
    simpa using hsplit
  -- the `Z`-degree of a vertex, and what an edge of `Z` costs
  have hpair_bound : ∀ z ∈ Z, ∀ z' ∈ Z, G.Adj z z' →
      (G.neighborFinset z ∩ Z).card + (G.neighborFinset z' ∩ Z).card + L1.card ≤ 8 := by
    intro z hz z' hz' hadj
    have h1 := hlemma3 z hz z' hz' hadj
    have h2 := hdeg_split z hz
    have h3 := hdeg_split z' hz'
    omega
  have hZne : Z.Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨z₀, hz₀⟩ := hZne
  rcases hkcases with hk | hk | hk | hk
  · -- k = 0 : `Z` has two vertices but needs eight ordered adjacent pairs
    rw [show (3 - k) * (3 - k) = 9 by rw [hk]] at hF2
    have hZ2 : Z.card = 2 := by omega
    have h1 := hsmall z₀ hz₀ 1 (fun w hw => by have := hdz_le w hw; omega)
    rw [hZ2] at h1
    have h2 := hdz_le z₀ hz₀
    omega
  · -- k = 1 : `Z` is a triangle, and a triangle edge violates Lemma 3
    rw [show (3 - k) * (3 - k) = 4 by rw [hk]] at hF2
    have hZ3 : Z.card = 3 := by omega
    have hall : ∀ z ∈ Z, (G.neighborFinset z ∩ Z).card = 2 := by
      intro z hz
      have h1 := hsmall z hz 2 (fun w hw => by have := hdz_le w hw; omega)
      rw [hZ3] at h1
      have h2 := hdz_le z hz
      omega
    have hd0 : (G.neighborFinset z₀ ∩ Z).card = 2 := hall z₀ hz₀
    obtain ⟨z₁, hz₁⟩ : (G.neighborFinset z₀ ∩ Z).Nonempty := by
      rw [← Finset.card_pos, hd0]; omega
    rw [Finset.mem_inter] at hz₁
    have hadj : G.Adj z₀ z₁ := by simpa using hz₁.1
    have := hpair_bound z₀ hz₀ z₁ hz₁.2 hadj
    rw [hd0, hall z₁ hz₁.2] at this
    omega
  · -- k = 2 : the only surviving case, killed by the domination argument
    rw [show (3 - k) * (3 - k) = 1 by rw [hk]] at hF2
    have hZ4 : Z.card = 4 := by omega
    have hL14 : L1.card = 4 := by omega
    -- every `Z`-degree is at most 2
    have hle2 : ∀ z ∈ Z, (G.neighborFinset z ∩ Z).card ≤ 2 := by
      intro z hz
      by_contra hcon
      push_neg at hcon
      have hz3 : (G.neighborFinset z ∩ Z).card = 3 := by
        have := hdz_le z hz
        omega
      have hsub : G.neighborFinset z ∩ Z ⊆ Z.erase z := by
        intro w hw
        rw [Finset.mem_inter] at hw
        have hadj : G.Adj z w := by simpa using hw.1
        exact Finset.mem_erase.mpr ⟨fun h => G.irrefl (h ▸ hadj), hw.2⟩
      have hb : ∀ z' ∈ G.neighborFinset z ∩ Z, (G.neighborFinset z' ∩ Z).card ≤ 1 := by
        intro z' hz'
        rw [Finset.mem_inter] at hz'
        have hadj : G.Adj z z' := by simpa using hz'.1
        have := hpair_bound z hz z' hz'.2 hadj
        omega
      have hbig' := hbig z hz 1 hb
      rw [hz3, hZ4] at hbig'
      omega
    -- so the `Z`-degrees are exactly 2, and `sp L₁ L₁ = 2`
    have hDle : sp G Z Z ≤ 8 := by
      rw [hD_eq]
      have := sum_le_of_forall_le (fun z => (G.neighborFinset z ∩ Z).card) hle2
      rw [hZ4] at this
      omega
    have hF2eq : sp G L1 L1 = 2 := by omega
    have heach : ∀ z ∈ Z, (G.neighborFinset z ∩ L1).card = 2 := by
      intro z hz
      have h1 := hsmall z hz 2 hle2
      have h2 := hdeg_split z hz
      have h3 := hle2 z hz
      rw [hZ4] at h1
      omega
    -- the two singleton differences, and the unique edge inside `L₁`
    obtain ⟨r, hr⟩ : ∃ r, G.neighborFinset x \ G.neighborFinset y = {r} :=
      Finset.card_eq_one.mp (by omega)
    obtain ⟨s, hs⟩ : ∃ s, G.neighborFinset y \ G.neighborFinset x = {s} :=
      Finset.card_eq_one.mp (by omega)
    have hrmem : r ∈ G.neighborFinset x \ G.neighborFinset y := by rw [hr]; exact mem_singleton_self r
    have hsmem : s ∈ G.neighborFinset y \ G.neighborFinset x := by rw [hs]; exact mem_singleton_self s
    have hrs : G.Adj r s := hforced r hrmem s hsmem
    have hrL1 : r ∈ L1 := hNx (Finset.mem_sdiff.mp hrmem).1
    have hsL1 : s ∈ L1 := hNy (Finset.mem_sdiff.mp hsmem).1
    have hrne : r ≠ s := by
      intro h
      exact (Finset.mem_sdiff.mp hsmem).2 (h ▸ (Finset.mem_sdiff.mp hrmem).1)
    -- every other vertex of `L₁` has no neighbour inside `L₁`
    have hzero : ∀ w ∈ L1, w ≠ r → w ≠ s → (G.neighborFinset w ∩ L1).card = 0 := by
      have hpairsub : ({r, s} : Finset V) ⊆ L1 := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hrL1
        · rw [Finset.mem_singleton] at hw'; exact hw' ▸ hsL1
      have hsdiff := Finset.sum_sdiff (f := fun w => (G.neighborFinset w ∩ L1).card) hpairsub
      have hpairsum : ∑ w ∈ ({r, s} : Finset V), (G.neighborFinset w ∩ L1).card
          = (G.neighborFinset r ∩ L1).card + (G.neighborFinset s ∩ L1).card :=
        Finset.sum_pair hrne
      have hr1 : 1 ≤ (G.neighborFinset r ∩ L1).card :=
        Finset.card_pos.mpr ⟨s, Finset.mem_inter.mpr ⟨by simpa using hrs, hsL1⟩⟩
      have hs1 : 1 ≤ (G.neighborFinset s ∩ L1).card :=
        Finset.card_pos.mpr ⟨r, Finset.mem_inter.mpr ⟨by simpa using hrs.symm, hrL1⟩⟩
      have htot : ∑ w ∈ L1, (G.neighborFinset w ∩ L1).card = 2 := by
        rw [← sp_eq_sum_inter]; exact hF2eq
      have hzerosum : ∑ w ∈ L1 \ ({r, s} : Finset V), (G.neighborFinset w ∩ L1).card = 0 := by
        omega
      intro w hw hwr hws
      refine Finset.sum_eq_zero_iff.mp hzerosum w ?_
      refine Finset.mem_sdiff.mpr ⟨hw, ?_⟩
      intro hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hwr h
      · exact hws (Finset.mem_singleton.mp h)
    -- a common neighbour of `x` and `y` is adjacent to every vertex of `Z`
    obtain ⟨w₁, hw₁⟩ : W.Nonempty := by rw [← Finset.card_pos]; omega
    rw [hWdef, Finset.mem_inter] at hw₁
    have hw₁x : G.Adj x w₁ := by simpa using hw₁.1
    have hw₁y : G.Adj y w₁ := by simpa using hw₁.2
    have hw₁L1 : w₁ ∈ L1 := hNx (by simpa using hw₁x)
    have hw₁r : w₁ ≠ r := by
      intro h
      exact (Finset.mem_sdiff.mp hrmem).2 (h ▸ (by simpa using hw₁y))
    have hw₁s : w₁ ≠ s := by
      intro h
      exact (Finset.mem_sdiff.mp hsmem).2 (h ▸ (by simpa using hw₁x))
    have hw₁iso : (G.neighborFinset w₁ ∩ L1).card = 0 := hzero w₁ hw₁L1 hw₁r hw₁s
    have hxD4 : ∀ z ∈ Z, z ≠ x := by
      intro z hz h
      have := mem_D4.mp (hZD4 hz)
      rw [h, hdx] at this
      omega
    have hyD4 : ∀ z ∈ Z, z ≠ y := by
      intro z hz h
      have := mem_D4.mp (hZD4 hz)
      rw [h, hdy] at this
      omega
    have hall : ∀ z ∈ Z, G.Adj z w₁ := by
      intro z hz
      by_contra hcon
      -- each `L₁`-neighbour of `z` is a common neighbour of `x` and `y`, other than `w₁`
      have hsub : G.neighborFinset z ∩ L1 ⊆ W.erase w₁ := by
        intro t ht
        rw [Finset.mem_inter] at ht
        have hadj : G.Adj z t := by simpa using ht.1
        have htne : t ≠ w₁ := fun h => hcon (h ▸ hadj)
        have htx : t ≠ x := by
          intro h
          have := mem_D4.mp (hL1D4 ht.2)
          rw [h, hdx] at this
          omega
        have hty : t ≠ y := by
          intro h
          have := mem_D4.mp (hL1D4 ht.2)
          rw [h, hdy] at this
          omega
        have hzw : z ≠ w₁ := fun h => hZnotL1 z hz (h ▸ hw₁L1)
        have hnotw : ¬ G.Adj t w₁ := by
          intro h
          have : w₁ ∈ G.neighborFinset t ∩ L1 :=
            Finset.mem_inter.mpr ⟨by simpa using h, hw₁L1⟩
          have hcard : 0 < (G.neighborFinset w₁ ∩ L1).card :=
            Finset.card_pos.mpr ⟨t, Finset.mem_inter.mpr ⟨by simpa using h.symm, ht.2⟩⟩
          omega
        have htxadj : G.Adj t x := by
          rcases hL.cross hadj hw₁x (hxD4 z hz) hzw htx htne with h | h | h | h
          · exact absurd h (hZx z hz)
          · exact absurd h hcon
          · exact h
          · exact absurd h hnotw
        have htyadj : G.Adj t y := by
          rcases hL.cross hadj hw₁y (hyD4 z hz) hzw hty htne with h | h | h | h
          · exact absurd h (hZy z hz)
          · exact absurd h hcon
          · exact h
          · exact absurd h hnotw
        refine Finset.mem_erase.mpr ⟨htne, ?_⟩
        rw [hWdef, Finset.mem_inter]
        exact ⟨by simpa using htxadj.symm, by simpa using htyadj.symm⟩
      have h1 := Finset.card_le_card hsub
      have h2 : (W.erase w₁).card = k - 1 := by
        rw [Finset.card_erase_of_mem (by rw [hWdef, Finset.mem_inter]; exact ⟨hw₁.1, hw₁.2⟩)]
      rw [heach z hz, h2] at h1
      omega
    -- `w₁` is adjacent to all four vertices of `Z` and to both of `x`, `y`
    have hsub : Z ∪ ({x, y} : Finset V) ⊆ G.neighborFinset w₁ := by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · simpa using (hall w h).symm
      · rcases Finset.mem_insert.mp h with rfl | h'
        · simpa using hw₁x.symm
        · rw [Finset.mem_singleton] at h'
          subst h'
          simpa using hw₁y.symm
    have hdisj2 : Disjoint Z ({x, y} : Finset V) := by
      rw [Finset.disjoint_right]
      intro w hw hwZ
      rcases Finset.mem_insert.mp hw with rfl | h'
      · exact hxD4 w hwZ rfl
      · rw [Finset.mem_singleton] at h'
        exact hyD4 w hwZ h'
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj2, hZ4,
      Finset.card_insert_of_notMem (by simpa using hxy), Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have := hd w₁
    omega
  · -- k = 3 : a vertex of large `Z`-degree caps the total below what is needed
    rw [show (3 - k) * (3 - k) = 0 by rw [hk]] at hF2
    have hZ5 : Z.card = 5 := by omega
    have hL13 : L1.card = 3 := by omega
    have hex : ∃ z ∈ Z, 3 ≤ (G.neighborFinset z ∩ Z).card := by
      by_contra hcon
      push_neg at hcon
      have hle : ∀ w ∈ Z, (G.neighborFinset w ∩ Z).card ≤ 2 := fun w hw => by
        have := hcon w hw; omega
      have := sum_le_of_forall_le (fun z => (G.neighborFinset z ∩ Z).card) hle
      rw [hZ5, ← hD_eq] at this
      omega
    obtain ⟨z, hz, hz3⟩ := hex
    have hzle : (G.neighborFinset z ∩ Z).card ≤ 4 := by
      have := hdz_le z hz
      omega
    have hb : ∀ z' ∈ G.neighborFinset z ∩ Z,
        (G.neighborFinset z' ∩ Z).card ≤ 5 - (G.neighborFinset z ∩ Z).card := by
      intro z' hz'
      rw [Finset.mem_inter] at hz'
      have hadj : G.Adj z z' := by simpa using hz'.1
      have := hpair_bound z hz z' hz'.2 hadj
      omega
    have hbig' := hbig z hz _ hb
    rw [hZ5] at hbig'
    set M := (G.neighborFinset z ∩ Z).card with hM
    interval_cases M <;> omega

/-! ### The theorem

Assembling the three cases.  `Realised 4 2 19` gives a graph on some `Fin n`; the
three hypotheses are converted to the forms used above and the degree sequence is
pinned by the handshake. -/

theorem contradiction (hd : ∀ w, G.degree w ≤ 4) (hL : Link G) (hm : (∑ w, G.degree w) = 38) :
    False := by
  have hh := handshake hd hL hm
  have h3 : (D3 G).card = 2 ∨ (D3 G).card = 6 ∨ (D3 G).card = 10 := by omega
  rcases h3 with h | h | h
  · exact not_two hd hL hm h
  · exact not_six hd hL hm h
  · exact not_ten hd hL hm h

theorem not_valid {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : MaxDegLE G 4) (ht : Tight G 2) (hcount : edgeCount G = 19) :
    False := by
  refine contradiction (G := G) (fun w => ?_) (link_of_tight ht) ?_
  · have hn : (G.neighborSet w).ncard = G.degree w := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    rw [← hn]
    exact hd w
  · rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ← Small.edgeCount_eq_card, hcount]

end NoNineteen

end H34
