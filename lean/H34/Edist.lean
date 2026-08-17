/-
Erdős problem #934 — helper API for `vertEdist` / `edgeEdist`.

`vertEdist` and `edgeEdist` are `⨅`s over
`Sym2` membership, and mathlib's `⨅`-over-`Sym2` API is thin.  Everything in the
finite-reduction lemma unfolds through the lemmas here, chiefly
`edgeEdist_eq_min_four`, so they are kept in their own module.

No `sorry` in this file.
-/
import H34.Defs

namespace H34

open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-! ### Small `ℕ∞` arithmetic

`vertEdist`/`edgeEdist` live in `ℕ∞`, but every layer index is a natural number.
These two lemmas are the only bridge needed: they turn a strict `ℕ∞` bound into a
non-strict one, and extract the underlying natural number. -/

/-- `x < n` in `ℕ∞` gives `x ≤ m` for any `m` with `n ≤ m + 1`. -/
theorem enat_le_of_lt_natCast {x : ℕ∞} {n m : ℕ} (h : x < (n : ℕ∞)) (hnm : n ≤ m + 1) :
    x ≤ (m : ℕ∞) := by
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
  subst hj
  have hjn : j < n := by exact_mod_cast h
  exact_mod_cast (by omega : j ≤ m)

/-- An `ℕ∞` value bounded by a natural number *is* a natural number. -/
theorem exists_natCast_of_le {x : ℕ∞} {n : ℕ} (h : x ≤ (n : ℕ∞)) :
    ∃ m : ℕ, m ≤ n ∧ x = (m : ℕ∞) := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
  subst hm
  exact ⟨m, by exact_mod_cast h, rfl⟩

/-! ### `⨅` over a `Sym2` -/

/-- An infimum over the (at most two) elements of `s(a, b)` is a binary `min`. -/
theorem iInf_mem_sym2 (f : V → ℕ∞) (a b : V) :
    ⨅ v ∈ s(a, b), f v = min (f a) (f b) := by
  refine le_antisymm (le_min ?_ ?_) (le_iInf fun v ↦ le_iInf fun hv ↦ ?_)
  · exact iInf_le_of_le a (iInf_le _ (Sym2.mem_mk_left a b))
  · exact iInf_le_of_le b (iInf_le _ (Sym2.mem_mk_right a b))
  · rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Four-fold `min` is invariant under transposing the middle two arguments.
Used to move between the two ways of unfolding `edgeEdist`. -/
theorem min_min_swap (p q r s : ℕ∞) :
    min (min p q) (min r s) = min (min p r) (min q s) := by
  simp only [min_left_comm, min_comm]

/-! ### `vertEdist` -/

@[simp]
theorem vertEdist_mk (w a b : V) :
    vertEdist G w s(a, b) = min (G.edist w a) (G.edist w b) :=
  iInf_mem_sym2 _ _ _

/-- `vertEdist` is bounded by the distance to any particular endpoint. -/
theorem vertEdist_le_edist {w c : V} {e : Sym2 V} (hc : c ∈ e) :
    vertEdist G w e ≤ G.edist w c :=
  iInf_le_of_le c (iInf_le _ hc)

/-- The infimum defining `vertEdist` is attained at an endpoint. -/
theorem exists_mem_vertEdist_eq (w : V) (e : Sym2 V) :
    ∃ c ∈ e, vertEdist G w e = G.edist w c := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases min_cases (G.edist w a) (G.edist w b) with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨a, Sym2.mem_mk_left a b, by rw [vertEdist_mk, h]⟩
    · exact ⟨b, Sym2.mem_mk_right a b, by rw [vertEdist_mk, h]⟩

/-- `vertEdist G · e` is `1`-Lipschitz for the graph metric. -/
theorem vertEdist_le_vertEdist_add (x y : V) (e : Sym2 V) :
    vertEdist G x e ≤ vertEdist G y e + G.edist x y := by
  obtain ⟨c, hc, hce⟩ := exists_mem_vertEdist_eq y e
  calc vertEdist G x e ≤ G.edist x c := vertEdist_le_edist hc
    _ ≤ G.edist x y + G.edist y c := SimpleGraph.edist_triangle
    _ = vertEdist G y e + G.edist x y := by rw [hce, add_comm]

/-- `vertEdist G w e = 0` exactly when `w` is an endpoint of `e`. -/
theorem vertEdist_eq_zero_iff {w : V} {e : Sym2 V} :
    vertEdist G w e = 0 ↔ w ∈ e := by
  constructor
  · intro h
    obtain ⟨c, hc, hce⟩ := exists_mem_vertEdist_eq w e
    rw [h] at hce
    rwa [SimpleGraph.edist_eq_zero_iff.mp hce.symm]
  · intro h
    exact le_antisymm (by simpa using vertEdist_le_edist (G := G) (w := w) (c := w) h) zero_le

/-! ### `edgeEdist` -/

/-- `edgeEdist` unfolded all the way to the four endpoint
distances. -/
theorem edgeEdist_eq_min_four (a b c d : V) :
    edgeEdist G s(a, b) s(c, d) =
      min (min (G.edist a c) (G.edist a d)) (min (G.edist b c) (G.edist b d)) := by
  rw [edgeEdist, iInf_mem_sym2, vertEdist_mk, vertEdist_mk]

/-- `edgeEdist` in terms of `vertEdist` of the endpoints of the *second* edge.
This is the form used when the first edge is the fixed base edge `e`. -/
theorem edgeEdist_mk_right (e : Sym2 V) (c d : V) :
    edgeEdist G e s(c, d) = min (vertEdist G c e) (vertEdist G d e) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [edgeEdist_eq_min_four, vertEdist_mk, vertEdist_mk,
      SimpleGraph.edist_comm (G := G) (u := c) (v := a),
      SimpleGraph.edist_comm (G := G) (u := c) (v := b),
      SimpleGraph.edist_comm (G := G) (u := d) (v := a),
      SimpleGraph.edist_comm (G := G) (u := d) (v := b), min_min_swap]

theorem edgeEdist_comm (e f : Sym2 V) : edgeEdist G e f = edgeEdist G f e := by
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      rw [edgeEdist_eq_min_four, edgeEdist_eq_min_four,
        SimpleGraph.edist_comm (G := G) (u := c) (v := a),
        SimpleGraph.edist_comm (G := G) (u := c) (v := b),
        SimpleGraph.edist_comm (G := G) (u := d) (v := a),
        SimpleGraph.edist_comm (G := G) (u := d) (v := b), min_min_swap]

/-- An edge, viewed as a set of vertices, has at most two elements. -/
theorem ncard_setOf_mem_le_two (e : Sym2 V) : {w : V | w ∈ e}.ncard ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hset : {w : V | w ∈ s(a, b)} = {a, b} := by ext w; simp [Sym2.mem_iff]
    rw [hset]
    exact le_trans (Set.ncard_insert_le _ _) (by simp)

/-! ### Walking one step closer -/

/-- If `G.edist w c = k + 1` then some neighbour of `w` is at distance `≤ k` from `c`. -/
theorem exists_adj_edist_le {w c : V} {k : ℕ} (h : G.edist w c = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ p, G.Adj w p ∧ G.edist p c ≤ (k : ℕ∞) := by
  obtain ⟨q, hq⟩ := SimpleGraph.exists_walk_of_edist_eq_coe h
  cases q with
  | nil => simp at hq
  | cons hadj q' =>
    refine ⟨_, hadj, ?_⟩
    have hlen : q'.length = k := by
      simp only [SimpleGraph.Walk.length_cons] at hq; omega
    calc G.edist _ c ≤ (q'.length : ℕ∞) := q'.edist_le
      _ = (k : ℕ∞) := by rw [hlen]

/-- The BFS step: a vertex at `vertEdist` exactly `k + 1` from `e` has a
neighbour at `vertEdist` exactly `k`. -/
theorem exists_adj_vertEdist_eq {e : Sym2 V} {w : V} {k : ℕ}
    (h : vertEdist G w e = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ p, G.Adj w p ∧ vertEdist G p e = (k : ℕ∞) := by
  obtain ⟨c, hc, hce⟩ := exists_mem_vertEdist_eq w e
  obtain ⟨p, hadj, hp⟩ := exists_adj_edist_le (hce.symm.trans h)
  refine ⟨p, hadj, le_antisymm ?_ ?_⟩
  · exact le_trans (vertEdist_le_edist hc) hp
  · -- `vertEdist w e ≤ vertEdist p e + 1`, and `vertEdist w e = k + 1`
    have hstep : vertEdist G w e ≤ vertEdist G p e + G.edist w p :=
      vertEdist_le_vertEdist_add w p e
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj, h] at hstep
    -- so `(k : ℕ∞) + 1 ≤ vertEdist p e + 1`
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top k) (le_trans (vertEdist_le_edist hc) hp))
    rw [← hm] at hstep ⊢
    have : k + 1 ≤ m + 1 := by
      have := hstep
      rw [show ((k + 1 : ℕ) : ℕ∞) = ((k : ℕ) : ℕ∞) + 1 by push_cast; ring,
        show ((m : ℕ) : ℕ∞) + 1 = ((m + 1 : ℕ) : ℕ∞) by push_cast; ring] at this
      exact_mod_cast this
    exact_mod_cast Nat.le_of_succ_le_succ this

end H34
