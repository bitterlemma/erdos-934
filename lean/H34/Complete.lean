/-
Erdős problem #934 — completeness of the encoder.

THE OBLIGATION.  A second review named the gap: the
certificates establish that 123 *formulas* are unsatisfiable, while `CubeUnsat p`
is a statement about *graphs*.  Bridging them needs the encoding to be
**complete** — every valid graph of profile `p` induces a satisfying assignment.
An over-constrained encoder deletes legitimate configurations, returns UNSAT for
free, and produces certificates that look exactly like the real ones.  Soundness
is *not* needed and is deliberately not proved: the refutation is what
rules configurations out.

THE SHAPE.  `assign G` is defined once, on all variables at once, by pattern
matching on `Vars.Var` — which is legitimate exactly because `Vars.code_inj` says
no two in-range variables share a number.  That is `assign_code` below, the lemma
the whole numbering file exists to make provable.  Completeness is then proved
family by family with symbolic indices; the clause list is never reified, which
is what keeps the kernel out of the cost wall described in `H34/Encode.lean`.

REGRESSION TEST — run this after any edit to `encode`, from `lean/H34`:

    lake env lean --run emit.lean 70 6 18 9 /tmp/o4.cnf && cadical -q /tmp/o4.cnf

It must print `s SATISFIABLE`, in about 5 s.  `(6,18,9)` is O₄'s own layer
profile, so a valid 70-edge graph exists there and a complete encoder must admit
it.  UNSATISFIABLE means the last change to `encode` over-constrained the
formula — the failure `lake build` cannot see, and the one an independent
review caught.  The temptation to adjust `encode`
while proving completeness is exactly when this is worth running.

The counter cells are defined from `edgeAssign`, not from `assign`, to break what
would otherwise be a circular definition: a cell holds a prefix count of the edge
literals, and the edge literals' values do not depend on any cell.  `assign` and
`edgeAssign` agree on every edge variable (`assign_eq_edgeAssign`), so
`Cnf.countTrue_congr` (in `H34/CnfAux.lean`) moves the counts between them.
-/
import H34.Encode
import H34.Wlog
import H34.CnfAux
import H34.Statement

namespace H34

namespace Complete

open scoped Classical

open Vars Cnf Encode Canonical

variable {n₁ n₂ n₃ : ℕ}

/-- The profile, as the encoder's argument. -/
abbrev prof (n₁ n₂ n₃ : ℕ) : ℕ × ℕ × ℕ := (n₁, n₂, n₃)

/-- The encoder's vertex count is the canonical layout's, definitionally. -/
theorem N_prof : N (prof n₁ n₂ n₃) = size n₁ n₂ n₃ := rfl

/-! ### Adjacency on raw indices

Everything the encoder says is about natural numbers, so the graph is read
through `adjB`, which is `G.Adj` on in-range indices and `false` elsewhere. -/

/-- Adjacency as a `Bool` on raw vertex indices. -/
noncomputable def adjB (G : SimpleGraph (Fin (size n₁ n₂ n₃))) (i j : ℕ) : Bool :=
  if h : i < size n₁ n₂ n₃ then
    if h' : j < size n₁ n₂ n₃ then decide (G.Adj ⟨i, h⟩ ⟨j, h'⟩) else false
  else false

theorem adjB_eq {G : SimpleGraph (Fin (size n₁ n₂ n₃))} {i j : ℕ}
    (hi : i < size n₁ n₂ n₃) (hj : j < size n₁ n₂ n₃) :
    adjB G i j = decide (G.Adj ⟨i, hi⟩ ⟨j, hj⟩) := by
  simp [adjB, hi, hj]

theorem adjB_comm {G : SimpleGraph (Fin (size n₁ n₂ n₃))} (i j : ℕ) :
    adjB G i j = adjB G j i := by
  unfold adjB
  by_cases hi : i < size n₁ n₂ n₃ <;> by_cases hj : j < size n₁ n₂ n₃ <;>
    simp [hi, hj, SimpleGraph.adj_comm]

theorem adjB_minmax {G : SimpleGraph (Fin (size n₁ n₂ n₃))} (i j : ℕ) :
    adjB G (min i j) (max i j) = adjB G i j := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, adjB_comm]

theorem adjB_of_mem {G : SimpleGraph (Fin (size n₁ n₂ n₃))} {u v : Fin (size n₁ n₂ n₃)}
    (h : G.Adj u v) : adjB G u.1 v.1 = true := by
  rw [adjB_eq u.2 v.2]
  simpa using h

theorem adj_of_adjB {G : SimpleGraph (Fin (size n₁ n₂ n₃))} {i j : ℕ}
    (hi : i < size n₁ n₂ n₃) (hj : j < size n₁ n₂ n₃) (h : adjB G i j = true) :
    G.Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [adjB_eq hi hj] at h
  simpa using h

theorem lt_of_adjB {G : SimpleGraph (Fin (size n₁ n₂ n₃))} {i j : ℕ}
    (h : adjB G i j = true) : i < size n₁ n₂ n₃ ∧ j < size n₁ n₂ n₃ := by
  by_contra hcon
  unfold adjB at h
  split at h
  · split at h
    · exact hcon ⟨by assumption, by assumption⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ### The edge-only assignment

Counter cells hold prefix counts of the edge literals, so their values have to be
defined from an assignment that is already fixed on the edge variables.  This is
that assignment; `assign` extends it and agrees with it wherever it matters. -/

/-- Pin a `decide` to a `Bool` by an iff.  `open scoped Classical` means the
instances here are `Classical.propDecidable`, which `simp`'s `decide` lemmas do
not see through, so this is done once by hand. -/
theorem decide_eq_bool {P : Prop} [Decidable P] {b : Bool} (h : P ↔ b = true) :
    decide P = b := by
  by_cases hp : P
  · rw [decide_eq_true hp, h.mp hp]
  · rw [decide_eq_false hp]
    cases b
    · rfl
    · exact absurd (h.mpr rfl) hp

/-- The assignment restricted to edge variables — everything else is `false`. -/
noncomputable def edgeAssign (G : SimpleGraph (Fin (size n₁ n₂ n₃))) (m : ℕ) : Assign :=
  fun t => decide (∃ i j, i < size n₁ n₂ n₃ ∧ j < size n₁ n₂ n₃ ∧
    code (size n₁ n₂ n₃) m (.E i j) = t ∧ adjB G i j = true)

theorem edgeAssign_eV {G : SimpleGraph (Fin (size n₁ n₂ n₃))} {m i j : ℕ}
    (hi : i < size n₁ n₂ n₃) (hj : j < size n₁ n₂ n₃) :
    edgeAssign G m (eV (prof n₁ n₂ n₃) m i j) = adjB G i j := by
  have hmin : min i j < size n₁ n₂ n₃ := lt_of_le_of_lt (min_le_left _ _) hi
  have hmax : max i j < size n₁ n₂ n₃ := max_lt hi hj
  have hiff : (∃ a b, a < size n₁ n₂ n₃ ∧ b < size n₁ n₂ n₃ ∧
      code (size n₁ n₂ n₃) m (.E a b) = eV (prof n₁ n₂ n₃) m i j ∧ adjB G a b = true)
      ↔ adjB G i j = true := by
    constructor
    · rintro ⟨a, b, ha, hb, hcode, hadj⟩
      have heq := code_inj (x := Var.E a b) (y := Var.E (min i j) (max i j))
        ⟨ha, hb⟩ ⟨hmin, hmax⟩ hcode
      simp only [Var.E.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rwa [← adjB_minmax]
    · intro h
      exact ⟨min i j, max i j, hmin, hmax, rfl, by rwa [adjB_minmax]⟩
  unfold edgeAssign
  exact decide_eq_bool hiff

/-! ### The full assignment

`varVal` gives every variable its intended meaning; `assign` is `varVal` read
through the numbering.  `assign_code` is where `Vars.code_inj` is used, and it is
the only place it is needed: without it the `∃ x` below could be witnessed by a
*different* variable that happened to collide, and `assign` would carry the wrong
truth value — the silent incompleteness `H34/Vars.lean` exists to rule out. -/

/-- The intended meaning of each variable.

* `mp v q` — `q` is adjacent to `v` and no earlier vertex of `q`'s block is.
* `P i j` — `i` and `j` are adjacent or have a common neighbour, i.e. their
  distance is at most `2`, which is exactly what the pair clauses need.
* the three counter families — the prefix counts their constraints run over,
  which is what `Cnf.CounterSpec` demands. -/
noncomputable def varVal (G : SimpleGraph (Fin (size n₁ n₂ n₃))) (m : ℕ) : Var → Bool
  | .E i j => adjB G i j
  | .mp v q => adjB G q v &&
      decide (∀ r, bstart (prof n₁ n₂ n₃) (blk (prof n₁ n₂ n₃) q) ≤ r → r < q →
        adjB G r v = false)
  | .P i j => adjB G i j ||
      decide (∃ c, c < size n₁ n₂ n₃ ∧ adjB G i c = true ∧ adjB G c j = true)
  | .T i j c => adjB G i c && adjB G c j
  | .sDeg v i j => decide (j ≤ countTrue (edgeAssign G m)
      (((nbrs (prof n₁ n₂ n₃) v).map fun w => eL (prof n₁ n₂ n₃) m v w).take (i + 1)))
  | .sFmd i j => decide (j ≤ countTrue (edgeAssign G m)
      (((nbrs (prof n₁ n₂ n₃) 0).map fun w => eL (prof n₁ n₂ n₃) m 0 w).take (i + 1)))
  | .sEc i j => decide (j ≤ countTrue (edgeAssign G m)
      (((edgePairs (prof n₁ n₂ n₃)).map fun q => eL (prof n₁ n₂ n₃) m q.1 q.2).take (i + 1)))

/-- **The satisfying assignment.** -/
noncomputable def assign (G : SimpleGraph (Fin (size n₁ n₂ n₃))) (m : ℕ) : Assign :=
  fun t => decide (∃ x : Var, Vars.Ok (size n₁ n₂ n₃) m x ∧
    code (size n₁ n₂ n₃) m x = t ∧ varVal G m x = true)

/-- **`assign` reads back what `varVal` put in.**  This is the lemma
`Vars.code_inj` exists for: it is what makes "define the assignment by cases on
the variable" a legitimate definition rather than an overloaded one. -/
theorem assign_code {G : SimpleGraph (Fin (size n₁ n₂ n₃))} {m : ℕ} {x : Var}
    (hx : Vars.Ok (size n₁ n₂ n₃) m x) :
    assign G m (code (size n₁ n₂ n₃) m x) = varVal G m x := by
  have hiff : (∃ y : Var, Vars.Ok (size n₁ n₂ n₃) m y ∧
      code (size n₁ n₂ n₃) m y = code (size n₁ n₂ n₃) m x ∧ varVal G m y = true)
      ↔ varVal G m x = true := by
    constructor
    · rintro ⟨y, hy, hcode, hval⟩
      cases code_inj hy hx hcode
      exact hval
    · intro h
      exact ⟨x, hx, rfl, h⟩
  unfold assign
  exact decide_eq_bool hiff

theorem assign_eV {G : SimpleGraph (Fin (size n₁ n₂ n₃))} {m i j : ℕ}
    (hi : i < size n₁ n₂ n₃) (hj : j < size n₁ n₂ n₃) :
    assign G m (eV (prof n₁ n₂ n₃) m i j) = adjB G i j := by
  have hmin : min i j < size n₁ n₂ n₃ := lt_of_le_of_lt (min_le_left _ _) hi
  have hmax : max i j < size n₁ n₂ n₃ := max_lt hi hj
  have := assign_code (G := G) (m := m) (x := .E (min i j) (max i j)) ⟨hmin, hmax⟩
  rw [eV, N_prof, this, varVal, adjB_minmax]

/-- `assign` and `edgeAssign` agree wherever the counters look. -/
theorem assign_eq_edgeAssign {G : SimpleGraph (Fin (size n₁ n₂ n₃))} {m i j : ℕ}
    (hi : i < size n₁ n₂ n₃) (hj : j < size n₁ n₂ n₃) :
    assign G m (eV (prof n₁ n₂ n₃) m i j) = edgeAssign G m (eV (prof n₁ n₂ n₃) m i j) := by
  rw [assign_eV hi hj, edgeAssign_eV hi hj]

/-! ### The layout, read through `blk`

The encoder only has an edge variable for an *allowed* pair, so completeness
needs every actual edge of a canonically laid out graph to be one.  That is
`adjAllowed_of_adj`, and it is where the reduction lemma's parts (c) and (b) —
adjacent vertices sit in layers differing by at most one, and the top layer is
independent — enter the encoder's justification. -/

section Layout

variable {G : SimpleGraph (Fin (size n₁ n₂ n₃))}

theorem blk_mono {i j : ℕ} (h : i ≤ j) : blk (prof n₁ n₂ n₃) i ≤ blk (prof n₁ n₂ n₃) j := by
  unfold blk Canonical.blockIdx
  split_ifs <;> omega

theorem blk_le_three (i : ℕ) : blk (prof n₁ n₂ n₃) i ≤ 3 := by
  unfold blk Canonical.blockIdx
  split_ifs <;> omega

/-- Adjacent vertices sit in layers differing by at most one.  `adj_layer_close`
in `Reduction.lean` says this but assumes a `Config`; the argument is only
`vertEdist_step`, so it is repeated here in the form the encoder needs. -/
theorem layer_le_succ {V : Type*} [Finite V] {H : SimpleGraph V} {e : Sym2 V} {x y : V}
    {a b : ℕ} (hx : x ∈ layer H e a) (hy : y ∈ layer H e b) (hxy : H.Adj x y) : a ≤ b + 1 := by
  have h := vertEdist_step (G := H) hxy e
  rw [mem_layer_iff.mp hx, mem_layer_iff.mp hy] at h
  have hc : ((a : ℕ) : ℕ∞) ≤ ((b + 1 : ℕ) : ℕ∞) := by push_cast; exact h
  exact_mod_cast hc

theorem blk_le_succ_of_adj (hl : CanonicalLayout G) {u v : Fin (size n₁ n₂ n₃)}
    (h : G.Adj u v) : blk (prof n₁ n₂ n₃) u.1 ≤ blk (prof n₁ n₂ n₃) v.1 + 1 :=
  layer_le_succ (hl.blocks u) (hl.blocks v) h

theorem not_blk_three_adj (hl : CanonicalLayout G) (ht : Tight G 3)
    {u v : Fin (size n₁ n₂ n₃)} (h : G.Adj u v)
    (hu : blk (prof n₁ n₂ n₃) u.1 = 3) (hv : blk (prof n₁ n₂ n₃) v.1 = 3) : False := by
  have h3u : u ∈ layer G s(v0, v1) 3 := by
    have hb := hl.blocks u
    rwa [show Canonical.blockIdx n₁ n₂ u.1 = 3 from hu] at hb
  have h3v : v ∈ layer G s(v0, v1) 3 := by
    have hb := hl.blocks v
    rwa [show Canonical.blockIdx n₁ n₂ v.1 = 3 from hv] at hb
  exact layer3_independent' ht hl.base u h3u v h3v h

theorem allowed_of_adj (hl : CanonicalLayout G) (ht : Tight G 3)
    {u v : Fin (size n₁ n₂ n₃)} (h : G.Adj u v) (hlt : u.1 < v.1) :
    allowed (prof n₁ n₂ n₃) u.1 v.1 = true := by
  have h1 : blk (prof n₁ n₂ n₃) v.1 ≤ blk (prof n₁ n₂ n₃) u.1 + 1 := blk_le_succ_of_adj hl h.symm
  have h2 : blk (prof n₁ n₂ n₃) u.1 ≤ blk (prof n₁ n₂ n₃) v.1 := blk_mono hlt.le
  have h3 : blk (prof n₁ n₂ n₃) u.1 ≠ 3 := by
    intro hu
    exact not_blk_three_adj hl ht h hu (le_antisymm (blk_le_three _) (hu ▸ h2))
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hlt, v.2⟩, h1⟩, h3⟩

/-- **Every edge of a canonically laid out graph is an allowed pair.**  Without
this the encoder would have no variable to record some edge with, and the graph
would fail to satisfy the formula for a purely bookkeeping reason. -/
theorem adjAllowed_of_adj (hl : CanonicalLayout G) (ht : Tight G 3)
    {u v : Fin (size n₁ n₂ n₃)} (h : G.Adj u v) :
    adjAllowed (prof n₁ n₂ n₃) u.1 v.1 = true := by
  have hne : u.1 ≠ v.1 := fun he => (G.ne_of_adj h) (Fin.ext he)
  unfold adjAllowed
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact allowed_of_adj hl ht h hlt
  · rw [min_eq_right hlt.le, max_eq_left hlt.le]
    exact allowed_of_adj hl ht h.symm hlt

/-! ### Family 1: the base edge -/

theorem famBase_complete (hl : CanonicalLayout G) (m : ℕ) :
    Sat (assign G m) (famBase (prof n₁ n₂ n₃) m) := by
  intro c hc
  rw [famBase, List.mem_singleton] at hc
  subst hc
  refine clauseTrue_of_mem (List.mem_singleton_self _) ?_
  have h0 : (0 : ℕ) < size n₁ n₂ n₃ := by show 0 < 2 + n₁ + n₂ + n₃; omega
  have h1 : (1 : ℕ) < size n₁ n₂ n₃ := by show 1 < 2 + n₁ + n₂ + n₃; omega
  rw [eL, litTrue_pos, assign_eV h0 h1]
  exact adjB_of_mem hl.base


/-! ### Blocks as index ranges -/

theorem bstart_zero : bstart (prof n₁ n₂ n₃) 0 = 0 := rfl
theorem bstart_one : bstart (prof n₁ n₂ n₃) 1 = 2 := rfl
theorem bstart_two : bstart (prof n₁ n₂ n₃) 2 = 2 + n₁ := rfl
theorem bstart_three : bstart (prof n₁ n₂ n₃) 3 = 2 + n₁ + n₂ := rfl
theorem bstart_four : bstart (prof n₁ n₂ n₃) 4 = size n₁ n₂ n₃ := rfl

theorem mem_blockRange {k w : ℕ} (hk : k ≤ 3) :
    w ∈ blockRange (prof n₁ n₂ n₃) k ↔
      bstart (prof n₁ n₂ n₃) k ≤ w ∧ w < bstart (prof n₁ n₂ n₃) (k + 1) := by
  rw [blockRange, List.mem_range'_1]
  interval_cases k <;> simp [bstart, Canonical.size, N] <;> omega

theorem lt_size_of_mem_blockRange {k w : ℕ} (hk : k ≤ 3)
    (h : w ∈ blockRange (prof n₁ n₂ n₃) k) : w < size n₁ n₂ n₃ := by
  rw [mem_blockRange hk] at h
  revert h
  interval_cases k <;> simp [bstart, Canonical.size, N] <;> omega

theorem blk_of_mem_blockRange {k w : ℕ} (hk : k ≤ 3)
    (h : w ∈ blockRange (prof n₁ n₂ n₃) k) : blk (prof n₁ n₂ n₃) w = k := by
  rw [mem_blockRange hk] at h
  revert h
  interval_cases k <;>
    simp only [bstart, Canonical.size, N, blk, Canonical.blockIdx] <;>
    intro h <;> split_ifs <;> omega

/-- The converse of `blk_of_mem_blockRange`: an in-range index lies in the block
its `blk` names.  Family 2 needs it to place the parent it produces. -/
theorem mem_blockRange_of_blk {k w : ℕ} (hk : k ≤ 3) (hw : w < size n₁ n₂ n₃)
    (h : blk (prof n₁ n₂ n₃) w = k) : w ∈ blockRange (prof n₁ n₂ n₃) k := by
  rw [mem_blockRange hk]
  revert h hw
  interval_cases k <;>
    simp only [bstart, Canonical.size, N, blk, Canonical.blockIdx] <;>
    intro hw h <;> split_ifs at h ⊢ <;> omega

/-! ### Family 2: every vertex outside the base block has a parent

The BFS step (`exists_adj_vertEdist_eq`) produces a neighbour one layer down, and
`CanonicalLayout.blocks` is what says the layer is the block. -/

theorem famParent_complete (hl : CanonicalLayout G) (m : ℕ) :
    Sat (assign G m) (famParent (prof n₁ n₂ n₃) m) := by
  intro c hc
  rw [famParent, List.mem_flatMap] at hc
  obtain ⟨k, hk, hc⟩ := hc
  rw [List.mem_range] at hk
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvN : v < size n₁ n₂ n₃ := lt_size_of_mem_blockRange (by omega) hv
  have hblkv : blk (prof n₁ n₂ n₃) v = k + 1 := blk_of_mem_blockRange (by omega) hv
  have hlayer : vertEdist G (⟨v, hvN⟩ : Fin (size n₁ n₂ n₃)) s(Canonical.v0, Canonical.v1)
      = ((k + 1 : ℕ) : ℕ∞) := by
    have hb := hl.blocks ⟨v, hvN⟩
    rw [show Canonical.blockIdx n₁ n₂ (⟨v, hvN⟩ : Fin (size n₁ n₂ n₃)).1 = k + 1 from hblkv] at hb
    exact mem_layer_iff.mp hb
  obtain ⟨q, hadj, hq⟩ := exists_adj_vertEdist_eq hlayer
  have hqblk : blk (prof n₁ n₂ n₃) q.1 = k := by
    have hb := mem_layer_iff.mp (hl.blocks q)
    rw [hq] at hb
    exact_mod_cast hb.symm
  refine clauseTrue_of_mem (show eL (prof n₁ n₂ n₃) m q.1 v ∈ _ from
    List.mem_map.mpr ⟨q.1, mem_blockRange_of_blk (by omega) q.2 hqblk, rfl⟩) ?_
  rw [eL, litTrue_pos, assign_eV q.2 hvN]
  exact adjB_of_mem hadj.symm

/-! ### Family 6a: the defining clauses of `mp`

No graph input at all.  `varVal (.mp v q)` is *defined* to be "`q` is adjacent to
`v` and no earlier vertex of `q`'s block is", which is literally what the three
clause shapes say, so each shape is discharged by whichever side of that
conjunction is available. -/

theorem famMpDef_complete (G : SimpleGraph (Fin (size n₁ n₂ n₃))) (m : ℕ) :
    Sat (assign G m) (famMpDef (prof n₁ n₂ n₃) m) := by
  intro c hc
  rw [famMpDef, List.mem_flatMap] at hc
  obtain ⟨k, hk, hc⟩ := hc
  rw [List.mem_range] at hk
  rw [List.mem_flatMap] at hc
  obtain ⟨v, hv, hc⟩ := hc
  rw [List.mem_flatMap] at hc
  obtain ⟨q, hq, hc⟩ := hc
  have hvN : v < size n₁ n₂ n₃ := lt_size_of_mem_blockRange (by omega) hv
  have hqN : q < size n₁ n₂ n₃ := lt_size_of_mem_blockRange (by omega) hq
  have hblkq : blk (prof n₁ n₂ n₃) q = k := blk_of_mem_blockRange (by omega) hq
  have hqlo : bstart (prof n₁ n₂ n₃) k ≤ q := ((mem_blockRange (by omega)).mp hq).1
  have hmp : assign G m (mpV (prof n₁ n₂ n₃) m v q) = varVal G m (.mp v q) :=
    assign_code ⟨hvN, hqN⟩
  have hval : varVal G m (Var.mp v q) =
      (adjB G q v && decide (∀ r, bstart (prof n₁ n₂ n₃) k ≤ r → r < q →
        adjB G r v = false)) := by rw [varVal, hblkq]
  -- the negative `mp` literal, available whenever the variable is false
  have hneg : varVal G m (Var.mp v q) = false →
      litTrue (assign G m) (Cnf.neg (mpV (prof n₁ n₂ n₃) m v q)) = true := by
    intro h
    rw [litTrue_neg, hmp, h]
    rfl
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_cons.mp hc with rfl | hc
    · -- `[-mp v q, e q v]` : `mp` implies `q` is a parent
      rcases Bool.eq_false_or_eq_true (varVal G m (Var.mp v q)) with hm | hm
      · rw [hval] at hm
        simp only [Bool.and_eq_true] at hm
        refine clauseTrue_of_mem (show eL (prof n₁ n₂ n₃) m q v ∈ _ by simp) ?_
        rw [eL, litTrue_pos, assign_eV hqN hvN]
        exact hm.1
      · exact clauseTrue_of_mem
          (show Cnf.neg (mpV (prof n₁ n₂ n₃) m v q) ∈ _ by simp) (hneg hm)
    · -- `[-mp v q, -e r v]` for each earlier `r` : no earlier parent
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range'_1] at hr
      have hrq : r < q := by omega
      have hrN : r < size n₁ n₂ n₃ := by omega
      rcases Bool.eq_false_or_eq_true (varVal G m (Var.mp v q)) with hm | hm
      · rw [hval] at hm
        simp only [Bool.and_eq_true] at hm
        have hB := of_decide_eq_true hm.2
        refine clauseTrue_of_mem (show eNL (prof n₁ n₂ n₃) m r v ∈ _ by simp) ?_
        rw [eNL, litTrue_neg, assign_eV hrN hvN, hB r hr.1 hrq]
        rfl
      · exact clauseTrue_of_mem
          (show Cnf.neg (mpV (prof n₁ n₂ n₃) m v q) ∈ _ by simp) (hneg hm)
  · -- `[-e q v, e r v …, mp v q]` : a parent with no earlier parent forces `mp`
    rw [List.mem_singleton] at hc
    subst hc
    rcases Bool.eq_false_or_eq_true (varVal G m (Var.mp v q)) with hm | hm
    · refine clauseTrue_of_mem
        (show Cnf.pos (mpV (prof n₁ n₂ n₃) m v q) ∈ _ by simp) ?_
      rw [litTrue_pos, hmp, hm]
    · rw [hval] at hm
      rcases Bool.eq_false_or_eq_true (adjB G q v) with hA | hA
      · -- `q` is a parent, so some earlier vertex must be one too
        have hB : decide (∀ r, bstart (prof n₁ n₂ n₃) k ≤ r → r < q →
            adjB G r v = false) = false := by
          rcases Bool.eq_false_or_eq_true
            (decide (∀ r, bstart (prof n₁ n₂ n₃) k ≤ r → r < q → adjB G r v = false)) with h | h
          · rw [hA, h] at hm
            exact absurd hm (by simp)
          · exact h
        have h2 := of_decide_eq_false hB
        push_neg at h2
        obtain ⟨r, hr1, hr2, hr3⟩ := h2
        have hrN : r < size n₁ n₂ n₃ := by omega
        have hrmem : r ∈ List.range' (bstart (prof n₁ n₂ n₃) k) (q - bstart (prof n₁ n₂ n₃) k) :=
          List.mem_range'_1.mpr ⟨hr1, by omega⟩
        refine clauseTrue_of_mem
          (show eL (prof n₁ n₂ n₃) m r v ∈ _ by
            simp only [List.mem_append, List.mem_cons, List.mem_map]
            exact Or.inl (Or.inr ⟨r, hrmem, rfl⟩)) ?_
        rw [eL, litTrue_pos, assign_eV hrN hvN]
        rcases Bool.eq_false_or_eq_true (adjB G r v) with h | h
        · exact h
        · exact absurd h hr3
      · -- `q` is not a parent at all
        refine clauseTrue_of_mem (show eNL (prof n₁ n₂ n₃) m q v ∈ _ by simp) ?_
        rw [eNL, litTrue_neg, assign_eV hqN hvN, hA]
        rfl

/-! ### The counting bridges

Families 3, 4 and 5 are cardinality constraints, and `Cnf.CounterSpec` asks for
prefix counts of *literals* while the graph supplies cardinalities of *sets* — a
`Set.ncard` of neighbours, and a `Set.ncard` of `Sym2` edges.  This is the one
place left where a construction is needed rather than an application, so it is
done once, generically: a nodup list whose entries are
distinguished by `f` enumerates `S` exactly once each, hence `S.ncard` is its
length.  Everything else in families 3–5 is bookkeeping. -/

/-- **List length as set cardinality.**  Instantiated twice below: at
neighbourhoods (`f` is "index as vertex") and at edges (`f` is "ordered pair as
`Sym2`"). -/
theorem ncard_eq_length {α β : Type*} {L : List α} {f : α → β} {S : Set β}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y)
    (hmem : ∀ b, b ∈ S ↔ ∃ x ∈ L, f x = b) : S.ncard = L.length := by
  classical
  have hnd' : (L.map f).Nodup := hnd.map_on hinj
  have hS : S = ↑(L.map f).toFinset := by
    ext b
    rw [hmem b]
    simp
  rw [hS, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd', List.length_map]

/-- A raw index read as a vertex.  Out-of-range indices get junk (via `%`), which
never matters: every list the bridges run over sits inside the range, and
`fv_val` is the only property used. -/
def fv (i : ℕ) : Fin (size n₁ n₂ n₃) :=
  ⟨i % size n₁ n₂ n₃, Nat.mod_lt _ (by show 0 < 2 + n₁ + n₂ + n₃; omega)⟩

theorem fv_val {i : ℕ} (h : i < size n₁ n₂ n₃) :
    (fv (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) i).1 = i := Nat.mod_eq_of_lt h

theorem fv_eq {i : ℕ} (h : i < size n₁ n₂ n₃) :
    fv (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) i = ⟨i, h⟩ := Fin.ext (fv_val h)

theorem fv_inj {i j : ℕ} (hi : i < size n₁ n₂ n₃) (hj : j < size n₁ n₂ n₃)
    (h : fv (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) i = fv j) : i = j := by
  have := congrArg Fin.val h
  rwa [fv_val hi, fv_val hj] at this

theorem mem_nbrs {v w : ℕ} :
    w ∈ nbrs (prof n₁ n₂ n₃) v ↔
      w < size n₁ n₂ n₃ ∧ adjAllowed (prof n₁ n₂ n₃) v w = true := by
  rw [nbrs, List.mem_filter, List.mem_range]
  exact Iff.rfl

theorem lt_of_allowed {i j : ℕ} (h : allowed (prof n₁ n₂ n₃) i j = true) :
    i < j ∧ j < size n₁ n₂ n₃ := by
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

theorem mem_edgePairs {i j : ℕ} :
    (i, j) ∈ edgePairs (prof n₁ n₂ n₃) ↔
      i < size n₁ n₂ n₃ ∧ allowed (prof n₁ n₂ n₃) i j = true := by
  rw [edgePairs, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hb⟩
    rw [List.mem_range] at ha
    obtain ⟨c, hc, hcd⟩ := List.mem_map.mp hb
    rw [List.mem_filter] at hc
    simp only [Prod.mk.injEq] at hcd
    obtain ⟨rfl, rfl⟩ := hcd
    exact ⟨ha, hc.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨i, List.mem_range.mpr h1,
      List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (lt_of_allowed h2).2, h2⟩, rfl⟩⟩

theorem nodup_edgePairs : (edgePairs (prof n₁ n₂ n₃)).Nodup := by
  rw [edgePairs, List.nodup_flatMap]
  constructor
  · intro i _
    exact List.Nodup.map (fun a b h => by simpa using h) (List.Nodup.filter _ List.nodup_range)
  · refine List.Pairwise.imp ?_ (List.pairwise_lt_range)
    intro a b hab x hx hx'
    obtain ⟨c, -, hc⟩ := List.mem_map.mp hx
    obtain ⟨d, -, hd⟩ := List.mem_map.mp hx'
    rw [← hc] at hd
    simp only [Prod.mk.injEq] at hd
    omega

/-- **The degree bridge.**  The literals of `nbrs v` that are true are exactly the
neighbours of `v`.  The `⊇` direction is the one with content: a neighbour that
was not an *allowed* pair would be missing from the list and the count would come
out short, so this is where `adjAllowed_of_adj` is needed. -/
theorem degLits_count (hl : CanonicalLayout G) (ht : Tight G 3) {m v : ℕ}
    (hv : v < size n₁ n₂ n₃) :
    countTrue (edgeAssign G m)
        ((nbrs (prof n₁ n₂ n₃) v).map fun w => eL (prof n₁ n₂ n₃) m v w)
      = (G.neighborSet ⟨v, hv⟩).ncard := by
  have hlit : ∀ w ∈ nbrs (prof n₁ n₂ n₃) v,
      litTrue (edgeAssign G m) (eL (prof n₁ n₂ n₃) m v w) = adjB G v w := by
    intro w hw
    rw [eL, litTrue_pos, edgeAssign_eV hv (mem_nbrs.mp hw).1]
  rw [countTrue_map hlit]
  have hL : ∀ w, w ∈ ((nbrs (prof n₁ n₂ n₃) v).filter fun w => adjB G v w) ↔
      w < size n₁ n₂ n₃ ∧ adjAllowed (prof n₁ n₂ n₃) v w = true ∧ adjB G v w = true := by
    intro w
    rw [List.mem_filter, mem_nbrs]
    tauto
  refine (ncard_eq_length (f := fun w => (fv w : Fin (size n₁ n₂ n₃)))
    (List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range)) ?_ ?_).symm
  · intro x hx y hy hxy
    exact fv_inj ((hL x).mp hx).1 ((hL y).mp hy).1 hxy
  · intro b
    constructor
    · intro hb
      have hadj : G.Adj ⟨v, hv⟩ b := hb
      refine ⟨b.1, (hL b.1).mpr ⟨b.2, adjAllowed_of_adj hl ht hadj, adjB_of_mem hadj⟩, ?_⟩
      exact fv_eq b.2 ▸ rfl
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hwN, -, hadjB⟩ := (hL w).mp hw
      have : G.Adj ⟨v, hv⟩ ⟨w, hwN⟩ := adj_of_adjB hv hwN hadjB
      rw [fv_eq hwN]
      exact this

/-- **The edge-count bridge.**  The heaviest of the three: a list of *ordered*
index pairs against an `ncard` of `Sym2`.  Injectivity is where `i < j` on every
allowed pair earns its keep — without it the two orientations of an edge would be
counted separately — and surjectivity again needs `adjAllowed_of_adj`. -/
theorem edgePairs_bounds {q : ℕ × ℕ} (hq : q ∈ edgePairs (prof n₁ n₂ n₃)) :
    q.1 < size n₁ n₂ n₃ ∧ q.2 < size n₁ n₂ n₃ ∧ q.1 < q.2 := by
  obtain ⟨i, j⟩ := q
  obtain ⟨hi, hal⟩ := mem_edgePairs.mp hq
  obtain ⟨hlt, hj⟩ := lt_of_allowed hal
  exact ⟨hi, hj, hlt⟩

theorem ecLits_count (hl : CanonicalLayout G) (ht : Tight G 3) {m : ℕ} :
    countTrue (edgeAssign G m)
        ((edgePairs (prof n₁ n₂ n₃)).map fun q => eL (prof n₁ n₂ n₃) m q.1 q.2)
      = edgeCount G := by
  have hpair : ∀ q ∈ edgePairs (prof n₁ n₂ n₃),
      q.1 < size n₁ n₂ n₃ ∧ q.2 < size n₁ n₂ n₃ ∧ q.1 < q.2 := fun _ hq => edgePairs_bounds hq
  have hlit : ∀ q ∈ edgePairs (prof n₁ n₂ n₃),
      litTrue (edgeAssign G m) (eL (prof n₁ n₂ n₃) m q.1 q.2) = adjB G q.1 q.2 := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := hpair q hq
    rw [eL, litTrue_pos, edgeAssign_eV h1 h2]
  rw [countTrue_map hlit]
  have hL : ∀ q, q ∈ ((edgePairs (prof n₁ n₂ n₃)).filter fun q => adjB G q.1 q.2) ↔
      q ∈ edgePairs (prof n₁ n₂ n₃) ∧ adjB G q.1 q.2 = true := fun q => List.mem_filter
  rw [edgeCount]
  refine (ncard_eq_length (f := fun q => s(fv q.1, fv q.2))
    (List.Nodup.filter _ nodup_edgePairs) ?_ ?_).symm
  · -- injective: `i < j` pins the orientation
    intro x hx y hy hxy
    obtain ⟨hx1, hx2, hxlt⟩ := hpair x ((hL x).mp hx).1
    obtain ⟨hy1, hy2, hylt⟩ := hpair y ((hL y).mp hy).1
    rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (fv_inj hx1 hy1 h1) (fv_inj hx2 hy2 h2)
    · have e1 := fv_inj hx1 hy2 h1
      have e2 := fv_inj hx2 hy1 h2
      omega
  · intro e
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · intro he
        have hadj : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp he
        -- orient the edge so that the smaller index comes first
        have hne : a.1 ≠ b.1 := fun h => (G.ne_of_adj hadj) (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · refine ⟨(a.1, b.1), (hL _).mpr ⟨mem_edgePairs.mpr ⟨a.2, allowed_of_adj hl ht hadj hlt⟩,
            adjB_of_mem hadj⟩, ?_⟩
          rw [fv_eq a.2, fv_eq b.2]
        · refine ⟨(b.1, a.1), (hL _).mpr ⟨mem_edgePairs.mpr
            ⟨b.2, allowed_of_adj hl ht hadj.symm hlt⟩, adjB_of_mem hadj.symm⟩, ?_⟩
          rw [fv_eq b.2, fv_eq a.2, Sym2.eq_swap]
      · rintro ⟨q, hq, heq⟩
        obtain ⟨hmem, hadjB⟩ := (hL q).mp hq
        obtain ⟨h1, h2, -⟩ := hpair q hmem
        rw [← heq, fv_eq h1, fv_eq h2]
        exact (SimpleGraph.mem_edgeSet G).mpr (adj_of_adjB h1 h2 hadjB)

/-! ### Family 6b: the least-index parent is non-decreasing

The clause family is about `mp`; `CanonicalLayout.minParentMono` is about
`Canonical.minParent`, an `sInf`.  Reconciling the two is the whole of the work,
and `minParent_eq` is where it happens: `varVal`'s reading of `mp v q` — `q` is a
parent and nothing earlier in its block is — pins the `sInf` to `q` exactly. -/

theorem bstart_le_of_blk {k w : ℕ} (hk : k ≤ 3) (h : blk (prof n₁ n₂ n₃) w = k) :
    bstart (prof n₁ n₂ n₃) k ≤ w := by
  revert h
  interval_cases k <;> simp only [bstart, blk, Canonical.blockIdx] <;>
    intro h <;> split_ifs at h <;> omega

theorem bstart_le_size {k : ℕ} (hk : k ≤ 4) :
    bstart (prof n₁ n₂ n₃) k ≤ size n₁ n₂ n₃ := by
  interval_cases k <;> simp only [bstart, Canonical.size, N] <;> omega

/-- **`varVal`'s `mp` is `Canonical.minParent`.**  `q` is in the set the `sInf`
ranges over, and every element below `q` would be an earlier parent, which the
second conjunct of `varVal (.mp v q)` forbids. -/
theorem minParent_eq {G : SimpleGraph (Fin (size n₁ n₂ n₃))} {k v q : ℕ}
    (hk : k ≤ 3) (hv : v < size n₁ n₂ n₃) (hq : q < size n₁ n₂ n₃)
    (hblkv : blk (prof n₁ n₂ n₃) v = k + 1) (hblkq : blk (prof n₁ n₂ n₃) q = k)
    (hadj : adjB G q v = true)
    (hmin : ∀ r, bstart (prof n₁ n₂ n₃) k ≤ r → r < q → adjB G r v = false) :
    Canonical.minParent G ⟨v, hv⟩ = q := by
  have hbq : Canonical.blockIdx n₁ n₂ q = k := hblkq
  have hbv : Canonical.blockIdx n₁ n₂ v = k + 1 := hblkv
  have hqmem : q ∈ insert (size n₁ n₂ n₃)
      {i | ∃ p ∈ Canonical.parents G (⟨v, hv⟩ : Fin (size n₁ n₂ n₃)), p.1 = i} := by
    refine Set.mem_insert_iff.mpr (Or.inr ⟨⟨q, hq⟩, ⟨adj_of_adjB hq hv hadj, ?_⟩, rfl⟩)
    show Canonical.blockIdx n₁ n₂ q + 1 = Canonical.blockIdx n₁ n₂ v
    rw [hbq, hbv]
  rw [Canonical.minParent]
  refine le_antisymm (Nat.sInf_le hqmem) (le_csInf ⟨q, hqmem⟩ ?_)
  rintro i hi
  rcases Set.mem_insert_iff.mp hi with rfl | ⟨p, ⟨hpadj, hpblk⟩, rfl⟩
  · omega
  · by_contra hlt
    push_neg at hlt
    have hbp : Canonical.blockIdx n₁ n₂ p.1 = k := by
      have h := hpblk
      show Canonical.blockIdx n₁ n₂ p.1 = k
      rw [show Canonical.blockIdx n₁ n₂ (⟨v, hv⟩ : Fin (size n₁ n₂ n₃)).1 = k + 1 from hbv] at h
      omega
    have hge : bstart (prof n₁ n₂ n₃) k ≤ p.1 := bstart_le_of_blk hk hbp
    have hfalse := hmin p.1 hge hlt
    rw [adjB_of_mem hpadj] at hfalse
    exact absurd hfalse (by simp)

theorem famMpMono_complete (hl : CanonicalLayout G) (m : ℕ) :
    Sat (assign G m) (famMpMono (prof n₁ n₂ n₃) m) := by
  intro c hc
  rw [famMpMono, List.mem_flatMap] at hc
  obtain ⟨k, hk, hc⟩ := hc
  rw [List.mem_range] at hk
  rw [List.mem_flatMap] at hc
  obtain ⟨v, hv, hc⟩ := hc
  rw [List.mem_range'_1] at hv
  rw [List.mem_flatMap] at hc
  obtain ⟨q, hq, hc⟩ := hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_range'_1] at hr
  -- `q` and `r` sit in block `k`, with `r` earlier
  have hqmem := (mem_blockRange (k := k) (by omega)).mp hq
  have hqN : q < size n₁ n₂ n₃ := lt_size_of_mem_blockRange (by omega) hq
  have hblkq : blk (prof n₁ n₂ n₃) q = k := blk_of_mem_blockRange (by omega) hq
  have hrq : r < q := by omega
  have hrN : r < size n₁ n₂ n₃ := by omega
  have hblkr : blk (prof n₁ n₂ n₃) r = k :=
    blk_of_mem_blockRange (by omega) ((mem_blockRange (by omega)).mpr ⟨hr.1, by omega⟩)
  -- `v` and `v+1` sit in block `k+1`
  have hb2 : bstart (prof n₁ n₂ n₃) (k + 2) ≤ size n₁ n₂ n₃ := bstart_le_size (by omega)
  have hv1 : v + 1 < bstart (prof n₁ n₂ n₃) (k + 2) := by omega
  have hvN : v < size n₁ n₂ n₃ := by omega
  have hv1N : v + 1 < size n₁ n₂ n₃ := by omega
  have hblkv : blk (prof n₁ n₂ n₃) v = k + 1 :=
    blk_of_mem_blockRange (by omega) ((mem_blockRange (by omega)).mpr
      ⟨hv.1, by show v < bstart (prof n₁ n₂ n₃) (k + 2); omega⟩)
  have hblkv1 : blk (prof n₁ n₂ n₃) (v + 1) = k + 1 :=
    blk_of_mem_blockRange (by omega) ((mem_blockRange (by omega)).mpr
      ⟨by omega, by show v + 1 < bstart (prof n₁ n₂ n₃) (k + 2); omega⟩)
  have hmpv : assign G m (mpV (prof n₁ n₂ n₃) m v q) = varVal G m (Var.mp v q) :=
    assign_code ⟨hvN, hqN⟩
  have hmpv1 : assign G m (mpV (prof n₁ n₂ n₃) m (v + 1) r) = varVal G m (Var.mp (v + 1) r) :=
    assign_code ⟨hv1N, hrN⟩
  rcases Bool.eq_false_or_eq_true (varVal G m (Var.mp v q)) with h1 | h1
  swap
  · refine clauseTrue_of_mem (show Cnf.neg (mpV (prof n₁ n₂ n₃) m v q) ∈ _ by simp) ?_
    rw [litTrue_neg, hmpv, h1]
    rfl
  rcases Bool.eq_false_or_eq_true (varVal G m (Var.mp (v + 1) r)) with h2 | h2
  swap
  · refine clauseTrue_of_mem (show Cnf.neg (mpV (prof n₁ n₂ n₃) m (v + 1) r) ∈ _ by simp) ?_
    rw [litTrue_neg, hmpv1, h2]
    rfl
  -- both `mp` variables true would make the least-index parent decrease
  exfalso
  rw [varVal, hblkq, Bool.and_eq_true] at h1
  rw [varVal, hblkr, Bool.and_eq_true] at h2
  have hmono := hl.minParentMono ⟨v, hvN⟩ ⟨v + 1, hv1N⟩ rfl
    (show Canonical.blockIdx n₁ n₂ v = Canonical.blockIdx n₁ n₂ (v + 1) by
      rw [show Canonical.blockIdx n₁ n₂ v = k + 1 from hblkv,
        show Canonical.blockIdx n₁ n₂ (v + 1) = k + 1 from hblkv1])
  rw [minParent_eq (by omega) hvN hqN hblkv hblkq h1.1 (of_decide_eq_true h1.2),
    minParent_eq (by omega) hv1N hrN hblkv1 hblkr h2.1 (of_decide_eq_true h2.2)] at hmono
  omega

/-! ### Family 7: the one-directional distance encoding

`varVal (.P i j)` is *defined* to be the truth of the clause body, so the
implication `P → body` is free.  What is not free is that the witness the body
offers really is one the encoder allocated a `T` variable for: a common
neighbour `c` of `i` and `j` gives two actual edges `{i,c}` and `{c,j}`, and
`adjAllowed_of_adj` is what says an actual edge is always an admissible pair.
This is the subtlety that bites. -/

theorem famPT_complete (hl : CanonicalLayout G) (ht : Tight G 3) (m : ℕ) :
    Sat (assign G m) (famPT (prof n₁ n₂ n₃) m) := by
  intro c hc
  rw [famPT, List.mem_flatMap] at hc
  obtain ⟨i, hi, hc⟩ := hc
  rw [List.mem_range, N_prof] at hi
  rw [List.mem_flatMap] at hc
  obtain ⟨j, hj, hc⟩ := hc
  rw [List.mem_range'_1, N_prof] at hj
  have hij : i < j := by omega
  have hjN : j < size n₁ n₂ n₃ := by omega
  have htv : ∀ w, tV (prof n₁ n₂ n₃) m i j w = code (size n₁ n₂ n₃) m (Var.T i j w) := by
    intro w
    rw [tV, min_eq_left hij.le, max_eq_right hij.le, N_prof]
  have hpv : pV (prof n₁ n₂ n₃) m i j = code (size n₁ n₂ n₃) m (Var.P i j) := by
    rw [pV, min_eq_left hij.le, max_eq_right hij.le, N_prof]
  rcases List.mem_append.mp hc with hc | hc
  · -- `T w` implies `w` really is a common neighbour
    rw [List.mem_flatMap] at hc
    obtain ⟨w, hw, hc⟩ := hc
    rw [List.mem_filter, List.mem_range, N_prof] at hw
    have hwN : w < size n₁ n₂ n₃ := hw.1
    have hT : assign G m (tV (prof n₁ n₂ n₃) m i j w) = varVal G m (Var.T i j w) := by
      rw [htv w]
      exact assign_code ⟨hi, hjN, hwN⟩
    have hneg : varVal G m (Var.T i j w) = false →
        litTrue (assign G m) (Cnf.neg (tV (prof n₁ n₂ n₃) m i j w)) = true := by
      intro h
      rw [litTrue_neg, hT, h]
      rfl
    have hc' : c = [Cnf.neg (tV (prof n₁ n₂ n₃) m i j w), eL (prof n₁ n₂ n₃) m i w] ∨
        c = [Cnf.neg (tV (prof n₁ n₂ n₃) m i j w), eL (prof n₁ n₂ n₃) m w j] := by
      simpa using hc
    rcases hc' with rfl | rfl
    · rcases Bool.eq_false_or_eq_true (varVal G m (Var.T i j w)) with hval | hval
      · rw [varVal, Bool.and_eq_true] at hval
        refine clauseTrue_of_mem (show eL (prof n₁ n₂ n₃) m i w ∈ _ by simp) ?_
        rw [eL, litTrue_pos, assign_eV hi hwN]
        exact hval.1
      · exact clauseTrue_of_mem (by simp) (hneg hval)
    · rcases Bool.eq_false_or_eq_true (varVal G m (Var.T i j w)) with hval | hval
      · rw [varVal, Bool.and_eq_true] at hval
        refine clauseTrue_of_mem (show eL (prof n₁ n₂ n₃) m w j ∈ _ by simp) ?_
        rw [eL, litTrue_pos, assign_eV hwN hjN]
        exact hval.2
      · exact clauseTrue_of_mem (by simp) (hneg hval)
  · -- the defining clause of `P`
    rw [List.mem_singleton] at hc
    subst hc
    rcases Bool.eq_false_or_eq_true (varVal G m (Var.P i j)) with hval | hval
    · rw [varVal, Bool.or_eq_true] at hval
      rcases hval with hadj | hex
      · -- `i` and `j` are adjacent, so the edge literal is in the clause
        have hallow : adjAllowed (prof n₁ n₂ n₃) i j = true :=
          adjAllowed_of_adj hl ht (adj_of_adjB hi hjN hadj)
        refine clauseTrue_of_mem (show eL (prof n₁ n₂ n₃) m i j ∈ _ by simp [hallow]) ?_
        rw [eL, litTrue_pos, assign_eV hi hjN]
        exact hadj
      · -- a common neighbour, and it is an admissible one
        obtain ⟨w, hwN, hiw, hwj⟩ := of_decide_eq_true hex
        have h1 : adjAllowed (prof n₁ n₂ n₃) i w = true :=
          adjAllowed_of_adj hl ht (adj_of_adjB hi hwN hiw)
        have h2 : adjAllowed (prof n₁ n₂ n₃) w j = true :=
          adjAllowed_of_adj hl ht (adj_of_adjB hwN hjN hwj)
        refine clauseTrue_of_mem (show Cnf.pos (tV (prof n₁ n₂ n₃) m i j w) ∈ _ by
          simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
          exact Or.inr ⟨w, ⟨by rw [N_prof]; exact hwN, by rw [h1, h2]; rfl⟩, rfl⟩) ?_
        rw [litTrue_pos, htv w, assign_code (x := Var.T i j w) ⟨hi, hjN, hwN⟩, varVal,
          hiw, hwj]
        rfl
    · refine clauseTrue_of_mem (show Cnf.neg (pV (prof n₁ n₂ n₃) m i j) ∈ _ by simp) ?_
      rw [litTrue_neg, hpv, assign_code (x := Var.P i j) ⟨hi, hjN⟩, hval]
      rfl

/-! ### Families 3, 4 and 5: the cardinality constraints

Each is one of `Cnf.lean`'s counter completeness lemmas plus a bridge.  The
`CounterSpec` obligation is mechanical — `assign_code` reads the cell back, and
`countTrue_assign_eq` moves the prefix count from `edgeAssign`, where `varVal`
defines it, to `assign`, where `CounterSpec` states it — so the only content is
the bound, which is exactly what the bridges supply. -/

theorem eL_ne_zero {m i j : ℕ} : eL (prof n₁ n₂ n₃) m i j ≠ 0 := by
  simp only [eL, Cnf.pos]
  omega

/-- The counter cells are defined from `edgeAssign` and constrained through
`assign`; on lists of edge literals the two counts agree. -/
theorem countTrue_assign_eq {G : SimpleGraph (Fin (size n₁ n₂ n₃))} {m : ℕ} {L : List ℤ}
    (h : ∀ l ∈ L, ∃ i j, i < size n₁ n₂ n₃ ∧ j < size n₁ n₂ n₃ ∧
      l = eL (prof n₁ n₂ n₃) m i j) :
    countTrue (assign G m) L = countTrue (edgeAssign G m) L := by
  refine countTrue_congr fun l hl => ?_
  obtain ⟨i, j, hi, hj, rfl⟩ := h l hl
  simp only [eL, litTrue_pos]
  exact assign_eq_edgeAssign hi hj

theorem nbrsLit {m v : ℕ} (hv : v < size n₁ n₂ n₃) {l : ℤ}
    (hl : l ∈ ((nbrs (prof n₁ n₂ n₃) v).map fun w => eL (prof n₁ n₂ n₃) m v w)) :
    ∃ i j, i < size n₁ n₂ n₃ ∧ j < size n₁ n₂ n₃ ∧ l = eL (prof n₁ n₂ n₃) m i j := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
  exact ⟨v, w, hv, (mem_nbrs.mp hw).1, rfl⟩

theorem ecLit {m : ℕ} {l : ℤ}
    (hl : l ∈ ((edgePairs (prof n₁ n₂ n₃)).map fun q => eL (prof n₁ n₂ n₃) m q.1 q.2)) :
    ∃ i j, i < size n₁ n₂ n₃ ∧ j < size n₁ n₂ n₃ ∧ l = eL (prof n₁ n₂ n₃) m i j := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  obtain ⟨h1, h2, -⟩ := edgePairs_bounds hq
  exact ⟨q.1, q.2, h1, h2, rfl⟩

theorem length_nbrsLits_le {m v : ℕ} :
    ((nbrs (prof n₁ n₂ n₃) v).map fun w => eL (prof n₁ n₂ n₃) m v w).length
      ≤ size n₁ n₂ n₃ := by
  rw [List.length_map, nbrs]
  have h := List.length_filter_le
    (fun w => adjAllowed (prof n₁ n₂ n₃) v w) (List.range (N (prof n₁ n₂ n₃)))
  rw [List.length_range] at h
  exact h

/-- Family 3, with the degree cap as a parameter.  `hd4` is the numbering's
capacity: `Vars.Ok` gives the `sDeg` counter `j < 5`. -/
theorem famDeg_completeP {d : ℕ} (hd4 : d ≤ 4) (hl : CanonicalLayout G) (ht : Tight G 3)
    (hd : MaxDegLE G d) (m : ℕ) :
    Sat (assign G m) (famDegP d (prof n₁ n₂ n₃) m) := by
  intro c hc
  rw [famDegP, List.mem_flatMap] at hc
  obtain ⟨v, hvr, hc⟩ := hc
  rw [List.mem_range] at hvr
  have hv : v < size n₁ n₂ n₃ := hvr
  refine atMost_complete ?_ ?_ ?_ c hc
  · intro l hl
    obtain ⟨i, j, -, -, rfl⟩ := nbrsLit hv hl
    exact eL_ne_zero
  · intro i j hi hj1 hj4
    have hiN : i < size n₁ n₂ n₃ := lt_of_lt_of_le hi length_nbrsLits_le
    have hok : Vars.Ok (size n₁ n₂ n₃) m (Var.sDeg v i j) := ⟨hv, hiN, by omega⟩
    show assign G m (code (size n₁ n₂ n₃) m (Var.sDeg v i j)) = _
    rw [assign_code hok, varVal,
      countTrue_assign_eq (fun _ hl => nbrsLit hv (List.mem_of_mem_take hl))]
  · rw [countTrue_assign_eq (fun _ hl => nbrsLit hv hl), degLits_count hl ht hv]
    exact hd _

/-- Family 3 at `d = 4` — the instance the flagship uses, statement unchanged. -/
theorem famDeg_complete (hl : CanonicalLayout G) (ht : Tight G 3) (hd : MaxDegLE G 4) (m : ℕ) :
    Sat (assign G m) (famDeg (prof n₁ n₂ n₃) m) :=
  famDeg_completeP (by norm_num) hl ht hd m

/-- Family 4: vertex `0` has degree at least `4`.  The floor is legitimate
because `degZero` makes vertex `0` a maximum-degree vertex and `Wlog`'s counting
bound says the maximum is at least `4` — the encoder's `force_max_deg` comment,
discharged. -/
theorem famFmd_completeP {d : ℕ} (hd1 : 1 ≤ d) (hl : CanonicalLayout G) (ht : Tight G 3)
    (hdeg0 : ∀ h0 : (0 : ℕ) < size n₁ n₂ n₃,
      d ≤ (G.neighborSet (⟨0, h0⟩ : Fin (size n₁ n₂ n₃))).ncard)
    (m : ℕ) : Sat (assign G m) (famFmdP d (prof n₁ n₂ n₃) m) := by
  intro c hc
  have h0 : (0 : ℕ) < size n₁ n₂ n₃ := by show 0 < 2 + n₁ + n₂ + n₃; omega
  have hdeg : d ≤ (G.neighborSet (⟨0, h0⟩ : Fin (size n₁ n₂ n₃))).ncard := hdeg0 h0
  have hncard : (G.neighborSet (⟨0, h0⟩ : Fin (size n₁ n₂ n₃))).ncard ≤ size n₁ n₂ n₃ := by
    have h := Set.ncard_le_ncard
      (Set.subset_univ (G.neighborSet (⟨0, h0⟩ : Fin (size n₁ n₂ n₃)))) Set.finite_univ
    simpa using h
  have hsize : d ≤ size n₁ n₂ n₃ := le_trans hdeg hncard
  refine atLeastSeq_complete (by omega) ?_ ?_ c hc
  · intro i j hi hj1 hj4
    have hiN : i < size n₁ n₂ n₃ := lt_of_lt_of_le hi length_nbrsLits_le
    have hok : Vars.Ok (size n₁ n₂ n₃) m (Var.sFmd i j) := ⟨hiN, by omega⟩
    show assign G m (code (size n₁ n₂ n₃) m (Var.sFmd i j)) = _
    rw [assign_code hok, varVal,
      countTrue_assign_eq (fun _ hl => nbrsLit h0 (List.mem_of_mem_take hl))]
  · rw [countTrue_assign_eq (fun _ hl => nbrsLit h0 hl), degLits_count hl ht h0]
    exact hdeg

/-- Family 4 at `d = 4` — statement unchanged.  `Wlog.four_le_deg_v0` is where the
`force_max_deg` floor is discharged, and it is now the only place the value `4`
meets the counting bound. -/
theorem famFmd_complete (hl : CanonicalLayout G) (ht : Tight G 3) (hm : 71 ≤ edgeCount G)
    (m : ℕ) : Sat (assign G m) (famFmd (prof n₁ n₂ n₃) m) :=
  famFmd_completeP (by norm_num) hl ht (fun _ => Wlog.four_le_deg_v0 hl ht hm) m

/-- Family 5, with the edge floor as a parameter. -/
theorem famEdgeCount_completeP {mfloor : ℕ} (hm1 : 1 ≤ mfloor) (hl : CanonicalLayout G)
    (ht : Tight G 3) (hm : mfloor ≤ edgeCount G)
    {m : ℕ} (hmlen : m = (edgePairs (prof n₁ n₂ n₃)).length) :
    Sat (assign G m) (famEdgeCountP mfloor (prof n₁ n₂ n₃) m (edgePairs (prof n₁ n₂ n₃))) := by
  intro c hc
  have hcount : countTrue (assign G m)
      ((edgePairs (prof n₁ n₂ n₃)).map fun q => eL (prof n₁ n₂ n₃) m q.1 q.2)
      = edgeCount G := by
    rw [countTrue_assign_eq (fun _ hl => ecLit hl)]
    exact ecLits_count hl ht
  have hlen : ((edgePairs (prof n₁ n₂ n₃)).map fun q => eL (prof n₁ n₂ n₃) m q.1 q.2).length
      = m := by rw [List.length_map, hmlen]
  have h71 : mfloor ≤ m := by
    have hle := countTrue_le_length (assign G m)
      ((edgePairs (prof n₁ n₂ n₃)).map fun q => eL (prof n₁ n₂ n₃) m q.1 q.2)
    rw [hcount, hlen] at hle
    omega
  refine atLeastSeq_complete (by omega) ?_ ?_ c hc
  · intro i j hi hj1 hj71
    rw [hlen] at hi
    have hok : Vars.Ok (size n₁ n₂ n₃) m (Var.sEc i j) := ⟨hi, by omega⟩
    show assign G m (code (size n₁ n₂ n₃) m (Var.sEc i j)) = _
    rw [assign_code hok, varVal,
      countTrue_assign_eq (fun _ hl => ecLit (List.mem_of_mem_take hl))]
  · rw [hcount]
    exact hm

/-- Family 5 at `mfloor = 71` — statement unchanged. -/
theorem famEdgeCount_complete (hl : CanonicalLayout G) (ht : Tight G 3) (hm : 71 ≤ edgeCount G)
    {m : ℕ} (hmlen : m = (edgePairs (prof n₁ n₂ n₃)).length) :
    Sat (assign G m) (famEdgeCount (prof n₁ n₂ n₃) m (edgePairs (prof n₁ n₂ n₃))) :=
  famEdgeCount_completeP (by norm_num) hl ht hm hmlen

/-! ### Family 8: tightness

`Tight G 3` puts two vertex-disjoint edges at `edgeEdist < 3`, so
`edgeEdist_eq_min_four` hands back one endpoint pair at `edist ≤ 2`.  The only
step with content is that such a pair — distinct, since the clause family skips
edges sharing an endpoint — is adjacent or has a common neighbour, which is
exactly `varVal`'s reading of `P`. -/

/-- A pair at `edist ≤ 2` is an edge or has a common neighbour. -/
theorem adj_or_common_of_edist_le_two {V : Type*} {H : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (h : H.edist u v ≤ ((2 : ℕ) : ℕ∞)) :
    H.Adj u v ∨ ∃ w, H.Adj u w ∧ H.Adj w v := by
  obtain ⟨k, hk2, hk⟩ := exists_natCast_of_le h
  interval_cases k
  · have hz : H.edist u v = 0 := by simpa using hk
    exact absurd (SimpleGraph.edist_eq_zero_iff.mp hz) hne
  · have h1 : H.edist u v = 1 := by simpa using hk
    exact Or.inl (SimpleGraph.edist_eq_one_iff_adj.mp h1)
  · obtain ⟨w, hadj, hw⟩ := exists_adj_edist_le (k := 1) (by simpa using hk)
    obtain ⟨l, hl1, hl⟩ := exists_natCast_of_le hw
    interval_cases l
    · have hz : H.edist w v = 0 := by simpa using hl
      have hwv : w = v := SimpleGraph.edist_eq_zero_iff.mp hz
      subst hwv
      exact Or.inl hadj
    · have h1 : H.edist w v = 1 := by simpa using hl
      exact Or.inr ⟨w, hadj, SimpleGraph.edist_eq_one_iff_adj.mp h1⟩

theorem mem_unorderedPairs {α : Type*} {l : List α} {e : α × α}
    (h : e ∈ unorderedPairs l) : e.1 ∈ l ∧ e.2 ∈ l := by
  induction l with
  | nil => simp [unorderedPairs] at h
  | cons z t ih =>
    rw [unorderedPairs, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact ⟨by simp, by simp [hw]⟩
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨by simp [h1], by simp [h2]⟩

/-- The `P` variable of a pair at `edist ≤ 2` is true.  `pV` orders its indices,
so both orientations have to be produced. -/
theorem pTrue_of_edist (m : ℕ) {x y : ℕ} (hx : x < size n₁ n₂ n₃) (hy : y < size n₁ n₂ n₃)
    (hne : x ≠ y) (hle : G.edist ⟨x, hx⟩ ⟨y, hy⟩ ≤ ((2 : ℕ) : ℕ∞)) :
    assign G m (pV (prof n₁ n₂ n₃) m x y) = true := by
  have hfne : (⟨x, hx⟩ : Fin (size n₁ n₂ n₃)) ≠ ⟨y, hy⟩ := fun h => hne (congrArg Fin.val h)
  have hmin : min x y < size n₁ n₂ n₃ := lt_of_le_of_lt (min_le_left _ _) hx
  have hmax : max x y < size n₁ n₂ n₃ := max_lt hx hy
  rw [pV, N_prof, assign_code (x := Var.P (min x y) (max x y)) ⟨hmin, hmax⟩, varVal]
  rcases adj_or_common_of_edist_le_two hfne hle with hadj | ⟨w, h1, h2⟩
  · rw [show adjB G (min x y) (max x y) = true by rw [adjB_minmax]; exact adjB_of_mem hadj]
    rfl
  · have hw1 : adjB G x w.1 = true := adjB_of_mem h1
    have hw2 : adjB G w.1 y = true := adjB_of_mem h2
    have hex : ∃ cc, cc < size n₁ n₂ n₃ ∧ adjB G (min x y) cc = true ∧
        adjB G cc (max x y) = true := by
      refine ⟨w.1, w.2, ?_, ?_⟩
      · rcases le_total x y with h | h
        · rw [min_eq_left h]; exact hw1
        · rw [min_eq_right h, adjB_comm]; exact hw2
      · rcases le_total x y with h | h
        · rw [max_eq_right h]; exact hw2
        · rw [max_eq_left h, adjB_comm]; exact hw1
    rw [decide_eq_true hex, Bool.or_true]

theorem famPairs_complete (ht : Tight G 3) (m : ℕ) :
    Sat (assign G m) (famPairs (prof n₁ n₂ n₃) m (edgePairs (prof n₁ n₂ n₃))) := by
  intro cl hcl
  rw [famPairs, List.mem_filterMap] at hcl
  obtain ⟨e, he, heq⟩ := hcl
  obtain ⟨he1, he2⟩ := mem_unorderedPairs he
  obtain ⟨⟨a, b⟩, ⟨x, y⟩⟩ := e
  dsimp only at he1 he2 heq
  split_ifs at heq with hcond
  · obtain rfl := Option.some.inj heq
    push_neg at hcond
    obtain ⟨ha, hb, -⟩ := edgePairs_bounds he1
    obtain ⟨hx, hy, -⟩ := edgePairs_bounds he2
    rcases Bool.eq_false_or_eq_true (adjB G a b) with hAB | hAB
    swap
    · refine clauseTrue_of_mem (show eNL (prof n₁ n₂ n₃) m a b ∈ _ by simp) ?_
      rw [eNL, litTrue_neg, assign_eV ha hb, hAB]
      rfl
    rcases Bool.eq_false_or_eq_true (adjB G x y) with hXY | hXY
    swap
    · refine clauseTrue_of_mem (show eNL (prof n₁ n₂ n₃) m x y ∈ _ by simp) ?_
      rw [eNL, litTrue_neg, assign_eV hx hy, hXY]
      rfl
    -- both edges are present, so tightness applies to them
    have htight := ht _ ((SimpleGraph.mem_edgeSet G).mpr (adj_of_adjB ha hb hAB)) _
      ((SimpleGraph.mem_edgeSet G).mpr (adj_of_adjB hx hy hXY))
    rw [edgeEdist_eq_min_four] at htight
    have h2 : min (min (G.edist ⟨a, ha⟩ ⟨x, hx⟩) (G.edist ⟨a, ha⟩ ⟨y, hy⟩))
        (min (G.edist ⟨b, hb⟩ ⟨x, hx⟩) (G.edist ⟨b, hb⟩ ⟨y, hy⟩)) ≤ ((2 : ℕ) : ℕ∞) :=
      enat_le_of_lt_natCast htight (by norm_num)
    rcases min_le_iff.mp h2 with h | h
    · rcases min_le_iff.mp h with h | h
      · exact clauseTrue_of_mem (show Cnf.pos (pV (prof n₁ n₂ n₃) m a x) ∈ _ by simp)
          (by rw [litTrue_pos]; exact pTrue_of_edist m ha hx hcond.1 h)
      · exact clauseTrue_of_mem (show Cnf.pos (pV (prof n₁ n₂ n₃) m a y) ∈ _ by simp)
          (by rw [litTrue_pos]; exact pTrue_of_edist m ha hy hcond.2.1 h)
    · rcases min_le_iff.mp h with h | h
      · exact clauseTrue_of_mem (show Cnf.pos (pV (prof n₁ n₂ n₃) m b x) ∈ _ by simp)
          (by rw [litTrue_pos]; exact pTrue_of_edist m hb hx hcond.2.2.1 h)
      · exact clauseTrue_of_mem (show Cnf.pos (pV (prof n₁ n₂ n₃) m b y) ∈ _ by simp)
          (by rw [litTrue_pos]; exact pTrue_of_edist m hb hy hcond.2.2.2 h)

/-! ### The encoder is complete

Nine families, one `Sat.append` chain.  The hypotheses are exactly the four the
canonicalisation lemma delivers. -/

theorem sat_encodeP {d mfloor : ℕ} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hm1 : 1 ≤ mfloor)
    (hl : CanonicalLayout G) (ht : Tight G 3) (hd : MaxDegLE G d)
    (hdeg0 : ∀ h0 : (0 : ℕ) < size n₁ n₂ n₃,
      d ≤ (G.neighborSet (⟨0, h0⟩ : Fin (size n₁ n₂ n₃))).ncard)
    (hm : mfloor ≤ edgeCount G) :
    Sat (assign G (edgePairs (prof n₁ n₂ n₃)).length) (encodeP d mfloor (prof n₁ n₂ n₃)) := by
  rw [encodeP]
  have h1 := famBase_complete (G := G) hl (edgePairs (prof n₁ n₂ n₃)).length
  have h2 := famParent_complete (G := G) hl (edgePairs (prof n₁ n₂ n₃)).length
  have h3 := famDeg_completeP (G := G) hd4 hl ht hd (edgePairs (prof n₁ n₂ n₃)).length
  have h4 := famFmd_completeP (G := G) hd1 hl ht hdeg0 (edgePairs (prof n₁ n₂ n₃)).length
  have h5 := famEdgeCount_completeP (G := G) hm1 hl ht hm
    (rfl : _ = (edgePairs (prof n₁ n₂ n₃)).length)
  have h6 := famMpDef_complete G (edgePairs (prof n₁ n₂ n₃)).length
  have h7 := famMpMono_complete (G := G) hl (edgePairs (prof n₁ n₂ n₃)).length
  have h8 := famPT_complete (G := G) hl ht (edgePairs (prof n₁ n₂ n₃)).length
  have h9 := famPairs_complete (G := G) ht (edgePairs (prof n₁ n₂ n₃)).length
  exact ((((((((h1.append h2).append h3).append h4).append h5).append h6).append h7).append
    h8).append h9)

/-- **The encoder is complete at `(d, mfloor) = (4, 71)`** — statement unchanged,
and now an instance of `sat_encodeP`. -/
theorem sat_encode (hl : CanonicalLayout G) (ht : Tight G 3) (hd : MaxDegLE G 4)
    (hm : 71 ≤ edgeCount G) :
    Sat (assign G (edgePairs (prof n₁ n₂ n₃)).length) (encode (prof n₁ n₂ n₃)) :=
  sat_encodeP (by norm_num) (by norm_num) (by norm_num) hl ht hd
    (fun _ => Wlog.four_le_deg_v0 hl ht hm) hm

end Layout

/-! ### The theorem the architecture exists to produce

`Cnf.Unsat (encode p)` for all `123` surviving profiles gives `CubesUnsat`, the
hypothesis `H34.h_three_four_of_cubes` is stated against.  The quantifier has to
be over *all* profiles at once and not pointwise: `exists_canonical` re-chooses
the base edge at a vertex of maximum degree, so it lands at *some* surviving
profile rather than the one the graph was presented with.  That
costs nothing, because the conclusion — `edgeCount ≤ 70` — does not mention the
profile. -/

theorem cubesUnsat_of_encode
    (h : ∀ p ∈ survivingProfiles, Cnf.Unsat (Encode.encode p)) : CubesUnsat := by
  intro p _ V inst G e hd ht _ _
  have := inst
  by_contra hgt
  have hm : 71 ≤ edgeCount G := by omega
  obtain ⟨n₁, n₂, n₃, G', hmem, hl, hd', ht', hcount⟩ := Canonical.exists_canonical G hd ht hm
  exact (h _ hmem) _ (sat_encode hl ht' hd' (by omega))

/-- **The `d = 3` control, reduced to its own 36 refutations.**  Same argument as
`cubesUnsat_of_encode`, through the parameterised canonicalisation and the
parameterised completeness theorem; the `d = 3` inputs are
`profile_mem_survivingThree'` (the case split, proved exhaustive) and
`Wlog.three_le_deg_v0` (the `force_max_deg` floor, from the counting bound at
`d = 2` — not from the published value this is establishing). -/
theorem cubesUnsatThree_of_encode
    (h : ∀ p ∈ survivingProfilesThree, Cnf.Unsat (Encode.encodeP 3 23 p)) :
    CubesUnsatThree := by
  intro p _ V inst G e hd ht _ _
  have := inst
  by_contra hgt
  have hm : 23 ≤ edgeCount G := by omega
  obtain ⟨n₁, n₂, n₃, G', hmem, hl, hd', ht', hcount⟩ :=
    Canonical.exists_canonicalP (by norm_num)
      (fun _ _ _ _ hd'' ht'' he'' hm'' => profile_mem_survivingThree' hd'' ht'' he'' hm'')
      G hd ht hm
  refine (h _ hmem) _ (sat_encodeP (by norm_num) (by norm_num) (by norm_num) hl ht' hd'
    (fun _ => Wlog.three_le_deg_v0 hl ht' (by omega)) (by omega))

/-- **`h₃(3) = 23`, conditional only on the 36 refutations.**  The published
control, reproduced by this development's own encoder rather than cited. -/
theorem h_three_three_of_encode
    (hcnf : ∀ p ∈ survivingProfilesThree, Cnf.Unsat (Encode.encodeP 3 23 p)) : H34.h 3 3 = 23 :=
  h_three_three_of_cubes (cubesUnsatThree_of_encode hcnf)

/-- **The headline, now conditional only on the `123` refutations of the formulas
this development itself defines.**  Compare `H34.h_three_four_of_cubes`, whose
hypothesis is about *graphs* and therefore silently carried the encoder
obligation.  That obligation is discharged above, so what is left to
supply from outside Lean is exactly the unsatisfiability of `123` explicit CNFs. -/
theorem h_three_four_of_encode
    (hcnf : ∀ p ∈ survivingProfiles, Cnf.Unsat (Encode.encode p)) : H34.h 3 4 = 71 :=
  h_three_four_of_cubes (cubesUnsat_of_encode hcnf)

end Complete

end H34
