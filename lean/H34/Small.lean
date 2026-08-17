/-
Erdős problem #934 — the small explicit cases.

Three witness graphs and the two decidable tightness criteria they are checked
against.  None of this touches the main theorem; it exists so that the control
values and the convention discussion in the paper are machine-checked rather
than asserted.

WHY A CRITERION AND NOT `decide` ON `Tight` ITSELF.  `Tight` is stated with
`edgeEdist`, an `⨅` over `ℕ∞` reading `SimpleGraph.edist`, which is an `sInf`
over walks and is not decidable.  What *is* decidable is a sufficient condition:
for `t = 2`, that some endpoint pair is equal or adjacent (`edist ≤ 1`); for
`t = 3`, that some endpoint pair is equal, adjacent, or has a common neighbour
(`edist ≤ 2`).  `tight_two_of` and `tight_three_of` below turn each into
`Tight`, and only the criterion is handed to `decide`.  Sufficiency is all that
is needed: every use is an upper bound on distances.

No `native_decide` and no new axioms: every theorem here reduces to `decide` on
a `Fin n` with `n ≤ 10`.
-/
import H34.Reduction

namespace H34

namespace Small

variable {V : Type*} {G : SimpleGraph V}

/-! ### The two decidable criteria -/

/-- `x` and `y` are equal or adjacent — the decidable stand-in for `edist ≤ 1`. -/
def Near (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

/-- `x` and `y` are at distance at most two along an exhibited witness — the
decidable stand-in for `edist ≤ 2`. -/
def Near2 (G : SimpleGraph V) (x y : V) : Prop := Near G x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y

instance [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (Near G) :=
  fun x y => inferInstanceAs (Decidable (x = y ∨ G.Adj x y))

instance [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (Near2 G) :=
  fun x y => inferInstanceAs (Decidable (Near G x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y))

theorem edist_le_one_of_near {x y : V} (h : Near G x y) : G.edist x y ≤ 1 := by
  rcases h with rfl | hadj
  · simp
  · exact le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hadj)

theorem edist_le_two_of_near2 {x y : V} (h : Near2 G x y) : G.edist x y ≤ ((2 : ℕ) : ℕ∞) := by
  rcases h with h | ⟨z, hxz, hzy⟩
  · exact le_trans (edist_le_one_of_near h) (by norm_num)
  · calc G.edist x y ≤ G.edist x z + G.edist z y := SimpleGraph.edist_triangle
      _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxz, SimpleGraph.edist_eq_one_iff_adj.mpr hzy]
      _ = ((2 : ℕ) : ℕ∞) := by norm_num

/-- **The `t = 2` criterion.**  Every two edges have an endpoint pair that is
equal or adjacent, hence at `edgeEdist ≤ 1 < 2`. -/
theorem tight_two_of (G : SimpleGraph V)
    (h : ∀ a b c d : V, G.Adj a b → G.Adj c d →
      Near G a c ∨ Near G a d ∨ Near G b c ∨ Near G b d) :
    Tight G 2 := by
  intro e he f hf
  induction e using Sym2.ind with
  | _ a b =>
  induction f using Sym2.ind with
  | _ c d =>
  rw [edgeEdist_eq_min_four]
  have key : min (min (G.edist a c) (G.edist a d)) (min (G.edist b c) (G.edist b d)) ≤ 1 := by
    rcases h a b c d he hf with hn | hn | hn | hn
    · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (edist_le_one_of_near hn)
    · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (edist_le_one_of_near hn)
    · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (edist_le_one_of_near hn)
    · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (edist_le_one_of_near hn)
  exact lt_of_le_of_lt key (by norm_num)

/-- **The `t = 3` criterion.**  Every two edges have an endpoint pair joined by a
walk of length at most two, hence at `edgeEdist ≤ 2 < 3`. -/
theorem tight_three_of (G : SimpleGraph V)
    (h : ∀ a b c d : V, G.Adj a b → G.Adj c d →
      Near2 G a c ∨ Near2 G a d ∨ Near2 G b c ∨ Near2 G b d) :
    Tight G 3 := by
  intro e he f hf
  induction e using Sym2.ind with
  | _ a b =>
  induction f using Sym2.ind with
  | _ c d =>
  rw [edgeEdist_eq_min_four]
  have key : min (min (G.edist a c) (G.edist a d)) (min (G.edist b c) (G.edist b d))
      ≤ ((2 : ℕ) : ℕ∞) := by
    rcases h a b c d he hf with hn | hn | hn | hn
    · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (edist_le_two_of_near2 hn)
    · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (edist_le_two_of_near2 hn)
    · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (edist_le_two_of_near2 hn)
    · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (edist_le_two_of_near2 hn)
  exact lt_of_le_of_lt key (by norm_num)

/-! ### Counting, for graphs whose adjacency is decidable

`MaxDegLE` and `edgeCount` are stated with `Set.ncard`; these are the two
one-line bridges to the `Finset` forms that `decide` can evaluate.  Both are
`O4.maxDeg` / `O4.edgeCount_eq` with the graph made a parameter. -/

theorem maxDegLE_of_card_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (h : ∀ a, (G.neighborFinset a).card ≤ d) : MaxDegLE G d := by
  intro a
  have hn : (G.neighborSet a).ncard = G.degree a := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  rw [hn, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact h a

theorem edgeCount_eq_card [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCount G = G.edgeFinset.card := by
  rw [edgeCount, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-! ### `C₇`, the witness for `h 3 2 = 8`

Maximum degree `2` forces a disjoint union of paths and cycles, and a path long
enough to carry `7` edges has two edges at distance `≥ 3`; the `7`-cycle is the
graph that fits.  Its two edge classes are at circular distance at most `2`
because three consecutive residues cannot all avoid `{0, ±1, ±2}` mod `7`. -/

/-- The `7`-cycle. -/
def C7 : SimpleGraph (Fin 7) where
  Adj a b := (a.1 + 1) % 7 = b.1 ∨ (b.1 + 1) % 7 = a.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel C7.Adj :=
  fun a b => inferInstanceAs (Decidable ((a.1 + 1) % 7 = b.1 ∨ (b.1 + 1) % 7 = a.1))

theorem C7_maxDeg : MaxDegLE C7 2 := maxDegLE_of_card_le C7 (by decide)

theorem C7_tight : Tight C7 3 := tight_three_of C7 (by decide)

theorem C7_edgeCount : edgeCount C7 = 7 := by rw [edgeCount_eq_card]; decide

theorem realised_seven : Realised 2 3 7 := ⟨7, C7, C7_maxDeg, C7_tight, C7_edgeCount⟩

/-- The counting bound at `d = 2`: `|L₁| ≤ 2`, `|L₂| ≤ |L₁|`, and the degree sum
gives `2m ≤ 2(2 + n₁ + n₂) + n₂ ≤ 14`.  This is `realised_le_seventy_nine` with
`d = 2`, and no search is involved. -/
theorem realised_le_seven {m : ℕ} (hm : Realised 2 3 m) : m ≤ 7 := by
  obtain ⟨n, G, hdeg, ht, rfl⟩ := hm
  by_cases hE : ∃ f, f ∈ G.edgeSet
  · obtain ⟨f, hf⟩ := hE
    have key := two_mul_edgeCount_le (e := f) hdeg ht hf
    have h1 : (layer G f 1).ncard ≤ 2 := by
      have := card_layer1' (d := 2) hdeg hf
      omega
    have h2 : (layer G f 2).ncard ≤ (layer G f 1).ncard := by
      have h := card_layer_succ' (e := f) (d := 2) (k := 0) hdeg
      norm_num at h
      exact h
    omega
  · push_neg at hE
    have hempty : G.edgeSet = ∅ := by
      ext f
      simp only [Set.mem_empty_iff_false, iff_false]
      exact hE f
    simp [edgeCount, hempty]

theorem bddAbove_realised_two_three : BddAbove {m | Realised 2 3 m} :=
  ⟨7, fun _ hm => realised_le_seven hm⟩

/-! ### `C₅[K̄₂]`, the `20`-edge witness at `(d, t) = (4, 2)`

Chung–Gyárfás–Tuza–Trotter's extremal graph: five independent pairs arranged in
a `5`-cycle, each vertex joined to the four vertices of the two neighbouring
pairs.  Two edges of a `5`-cycle blow-up always have consecutive blocks
somewhere, which is why every edge pair is at distance at most `1`. -/

/-- `C₅[K̄₂]` on `10` vertices: block of `v` is `v / 2`, blocks joined cyclically. -/
def C5K2 : SimpleGraph (Fin 10) where
  Adj a b := (a.1 / 2 + 1) % 5 = b.1 / 2 ∨ (b.1 / 2 + 1) % 5 = a.1 / 2
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel C5K2.Adj :=
  fun a b => inferInstanceAs (Decidable ((a.1 / 2 + 1) % 5 = b.1 / 2 ∨ (b.1 / 2 + 1) % 5 = a.1 / 2))

theorem C5K2_maxDeg : MaxDegLE C5K2 4 := maxDegLE_of_card_le C5K2 (by decide)

theorem C5K2_tight : Tight C5K2 2 := tight_two_of C5K2 (by decide)

theorem C5K2_edgeCount : edgeCount C5K2 = 20 := by rw [edgeCount_eq_card]; decide

theorem realised_twenty : Realised 4 2 20 := ⟨10, C5K2, C5K2_maxDeg, C5K2_tight, C5K2_edgeCount⟩

/-! ### An `18`-edge witness at `(d, t) = (4, 2)`

PROVENANCE.  Not a named graph: the edge list is the model returned by a
cover-based SAT instance at `m = 18`, relabelled onto `Fin 9` and
re-checked here from scratch.  It is `4`-regular on `9` vertices.  Nothing about
where it came from is load-bearing: `decide` verifies the three properties
directly. -/

/-- The `18` edges, as ordered index pairs. -/
def edges18 : List (ℕ × ℕ) :=
  [(0, 3), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4),
   (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8), (5, 8)]

/-- The `18`-edge graph. -/
def G18 : SimpleGraph (Fin 9) where
  Adj a b := (a.1, b.1) ∈ edges18 ∨ (b.1, a.1) ∈ edges18
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G18.Adj :=
  fun a b => inferInstanceAs (Decidable ((a.1, b.1) ∈ edges18 ∨ (b.1, a.1) ∈ edges18))

theorem G18_maxDeg : MaxDegLE G18 4 := maxDegLE_of_card_le G18 (by decide)

theorem G18_tight : Tight G18 2 := tight_two_of G18 (by decide)

theorem G18_edgeCount : edgeCount G18 = 18 := by rw [edgeCount_eq_card]; decide

theorem realised_eighteen : Realised 4 2 18 := ⟨9, G18, G18_maxDeg, G18_tight, G18_edgeCount⟩

/-! ### A `22`-edge witness at `(d, t) = (3, 3)`

PROVENANCE.  The model the `d = 3` control run returned at `m = 22`, on `15` vertices with maximum
degree `3`.  As with `G18`, provenance is not load-bearing: `decide` re-checks the
three properties from scratch.

This is the **lower half of the published `h₃(3) = 23`** (Cambie–Cames van
Batenburg–de Joannis de Verclos–Kang).  The upper half needs the `d = 3` sweep and
therefore the encoder, and is still a target. -/

/-- The `22` edges, as ordered index pairs. -/
def edges22 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 10),
   (4, 11), (5, 12), (5, 13), (6, 14), (7, 11), (7, 12), (8, 10), (8, 12), (9, 11),
   (9, 13), (10, 14), (13, 14)]

/-- The `22`-edge graph, on `15` vertices. -/
def G22 : SimpleGraph (Fin 15) where
  Adj a b := (a.1, b.1) ∈ edges22 ∨ (b.1, a.1) ∈ edges22
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G22.Adj :=
  fun a b => inferInstanceAs (Decidable ((a.1, b.1) ∈ edges22 ∨ (b.1, a.1) ∈ edges22))

theorem G22_maxDeg : MaxDegLE G22 3 := maxDegLE_of_card_le G22 (by decide)

theorem G22_tight : Tight G22 3 := tight_three_of G22 (by decide)

theorem G22_edgeCount : edgeCount G22 = 22 := by rw [edgeCount_eq_card]; decide

theorem realised_twentytwo : Realised 3 3 22 := ⟨15, G22, G22_maxDeg, G22_tight, G22_edgeCount⟩

/-- The counting bound at `d = 3`: `|L₁| ≤ 4`, `|L₂| ≤ 2|L₁|`, and the degree sum
gives `2m ≤ 3(2 + n₁ + n₂) + 2n₂ ≤ 58`.  This is `Wlog.edgeCount_le_29` without
the `Config` packaging, and it is what supplies `BddAbove` at `(3, 3)`. -/
theorem realised_le_twentynine {m : ℕ} (hm : Realised 3 3 m) : m ≤ 29 := by
  obtain ⟨n, G, hdeg, ht, rfl⟩ := hm
  by_cases hE : ∃ f, f ∈ G.edgeSet
  · obtain ⟨f, hf⟩ := hE
    have key := two_mul_edgeCount_le (e := f) hdeg ht hf
    have h1 : (layer G f 1).ncard ≤ 4 := by
      have := card_layer1' (d := 3) hdeg hf
      omega
    have h2 : (layer G f 2).ncard ≤ 2 * (layer G f 1).ncard := by
      have h := card_layer_succ' (e := f) (d := 3) (k := 0) hdeg
      norm_num at h
      exact h
    omega
  · push_neg at hE
    have hempty : G.edgeSet = ∅ := by
      ext f
      simp only [Set.mem_empty_iff_false, iff_false]
      exact hE f
    simp [edgeCount, hempty]

theorem bddAbove_realised_three_three : BddAbove {m | Realised 3 3 m} :=
  ⟨29, fun _ hm => realised_le_twentynine hm⟩


/-! ### `t = 2` implies `t = 3`

Needed twice: to get boundedness at `(4, 2)` from the counting bound, which is
stated for `Tight G 3`, and to place the `20`-edge witness inside `maxEdges`. -/

theorem tight_three_of_tight_two (ht : Tight G 2) : Tight G 3 := by
  intro e he f hf
  exact lt_of_lt_of_le (ht e he f hf) (by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 3))

theorem realised_le_seventy_nine_two {m : ℕ} (hm : Realised 4 2 m) : m ≤ 79 := by
  obtain ⟨n, G, hdeg, ht, rfl⟩ := hm
  exact realised_le_seventy_nine ⟨n, G, hdeg, tight_three_of_tight_two ht, rfl⟩

theorem bddAbove_realised_four_two : BddAbove {m | Realised 4 2 m} :=
  ⟨79, fun _ hm => realised_le_seventy_nine_two hm⟩

end Small

end H34
