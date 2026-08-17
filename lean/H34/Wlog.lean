/-
Erdős problem #934 — the `force_max_deg` WLOG.

`layered.py` adds a clause family asserting that vertex `0` has degree at least
`d`, with the comment "WLOG vertex 0 has maximum degree; justified separately by
the fact that `Delta <= d-1` already caps the edge count below `m_atleast`".
Half of that is a relabelling and is discharged by `CanonicalLayout.degZero`.
The other half is a real inequality, and it is the only completeness obligation
of the encoder that needs an input beyond `CanonicalLayout`.

The inequality is *ours*: at `d = 3` the counting bound already gives `m ≤ 29`,
so a graph with `71` edges cannot have maximum degree `3`, and the floor clause
excludes nothing.  It came from reading the encoder source rather than its prose — the alternative justification, via the
published `h₃(3) = 23`, would have imported an unproved control into the trust
base of the main theorem.  Nothing here depends on it.
-/
import H34.Reduction
import H34.Canonical

namespace H34

namespace Wlog

open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- At maximum degree `3` the counting bound caps the edge count at `29`.

The three inputs are the layer bounds `|L₁| ≤ 2(d-1) = 4` and
`|L₂| ≤ (d-1)|L₁| ≤ 8`, and the doubled counting lemma
`2m ≤ d(2 + |L₁| + |L₂|) + (d-1)|L₂|`, which at `d = 3` reads
`2m ≤ 3·14 + 16 = 58`. -/
theorem edgeCount_le_29 {e : Sym2 V} (hdeg : MaxDegLE G 3) (ht : Tight G 3)
    (he : e ∈ G.edgeSet) : edgeCount G ≤ 29 := by
  have h1 : (layer G e 1).ncard ≤ 4 := by
    have h := card_layer1' (d := 3) hdeg he
    norm_num at h
    exact h
  have h2 : (layer G e 2).ncard ≤ 2 * (layer G e 1).ncard := by
    have h := card_layer_succ' (G := G) (e := e) (d := 3) hdeg (k := 0)
    norm_num at h
    exact h
  have hcount := two_mul_edgeCount_le (d := 3) hdeg ht he
  norm_num at hcount
  omega

/-- A graph with an edge has an edge, spelled out because `edgeCount` is an
`ncard` and the empty case has to be excluded by hand. -/
theorem exists_edge (hm : 1 ≤ edgeCount G) : ∃ e, e ∈ G.edgeSet := by
  by_contra hE
  push_neg at hE
  have hempty : G.edgeSet = ∅ := by
    ext f
    simp only [Set.mem_empty_iff_false, iff_false]
    exact hE f
  rw [edgeCount, hempty, Set.ncard_empty] at hm
  omega

/-- **The `force_max_deg` WLOG.**  A `3`-tight graph with at least `71` edges has
a vertex of degree at least `4`, because one with maximum degree `3` has at most
`29`.  No hypothesis on the maximum degree is needed. -/
theorem exists_deg_four (ht : Tight G 3) (hm : 71 ≤ edgeCount G) :
    ∃ v : V, 4 ≤ (G.neighborSet v).ncard := by
  by_contra hall
  push_neg at hall
  have h3 : MaxDegLE G 3 := fun v => by have := hall v; omega
  obtain ⟨e, he⟩ := exists_edge (by omega : 1 ≤ edgeCount G)
  have := edgeCount_le_29 h3 ht he
  omega

/-- The form the encoder's `force_max_deg` family needs: in canonical layout the
floor clause is satisfied at vertex `0`, because `degZero` makes it the maximum
and the maximum is at least `4`. -/
theorem four_le_deg_v0 {n₁ n₂ n₃ : ℕ} {G : SimpleGraph (Fin (Canonical.size n₁ n₂ n₃))}
    (hl : Canonical.CanonicalLayout G) (ht : Tight G 3) (hm : 71 ≤ edgeCount G) :
    4 ≤ (G.neighborSet (Canonical.v0 (n₁ := n₁) (n₂ := n₂) (n₃ := n₃))).ncard := by
  obtain ⟨v, hv⟩ := exists_deg_four ht hm
  exact le_trans hv (hl.degZero v)

/-! ### The same WLOG at `d = 3`

The `h₃(3) = 23` control needs the identical argument one degree down: a
`3`-tight graph with at least `23` edges has a vertex of degree at least `3`,
because one with maximum degree `2` has at most `7`.  As at `d = 4`, this uses
only the counting bound, not the published value it is helping to establish. -/

/-- At maximum degree `2` the counting bound caps the edge count at `7`:
`|L₁| ≤ 2`, `|L₂| ≤ |L₁|`, and `2m ≤ 2(2 + |L₁| + |L₂|) + |L₂| ≤ 14`. -/
theorem edgeCount_le_7 {e : Sym2 V} (hdeg : MaxDegLE G 2) (ht : Tight G 3)
    (he : e ∈ G.edgeSet) : edgeCount G ≤ 7 := by
  have h1 : (layer G e 1).ncard ≤ 2 := by
    have h := card_layer1' (d := 2) hdeg he
    norm_num at h
    exact h
  have h2 : (layer G e 2).ncard ≤ (layer G e 1).ncard := by
    have h := card_layer_succ' (G := G) (e := e) (d := 2) hdeg (k := 0)
    norm_num at h
    exact h
  have hcount := two_mul_edgeCount_le (d := 2) hdeg ht he
  norm_num at hcount
  omega

/-- **The `force_max_deg` WLOG at `d = 3`.** -/
theorem exists_deg_three (ht : Tight G 3) (hm : 23 ≤ edgeCount G) :
    ∃ v : V, 3 ≤ (G.neighborSet v).ncard := by
  by_contra hall
  push_neg at hall
  have h2 : MaxDegLE G 2 := fun v => by have := hall v; omega
  obtain ⟨e, he⟩ := exists_edge (by omega : 1 ≤ edgeCount G)
  have := edgeCount_le_7 h2 ht he
  omega

/-- The form `famFmd_completeP` needs at `d = 3`. -/
theorem three_le_deg_v0 {n₁ n₂ n₃ : ℕ} {G : SimpleGraph (Fin (Canonical.size n₁ n₂ n₃))}
    (hl : Canonical.CanonicalLayout G) (ht : Tight G 3) (hm : 23 ≤ edgeCount G) :
    3 ≤ (G.neighborSet (Canonical.v0 (n₁ := n₁) (n₂ := n₂) (n₃ := n₃))).ncard := by
  obtain ⟨v, hv⟩ := exists_deg_three ht hm
  exact le_trans hv (hl.degZero v)

end Wlog

end H34
