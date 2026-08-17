/-
Erdős problem #934 — CNF semantics, and the sequential counter.

Groundwork for the encoder: define the encoding *in Lean*, prove
completeness against it, emit DIMACS from that definition, and refute the emitted
files.  This file is the part of that which has nothing to do with graphs.

Literals are DIMACS integers — variable `v` is the integer `v + 1`, its negation
`-(v + 1)` — so that emission is a print and the objects reasoned about are the
objects refuted.  Nothing here is ever *reified*: the completeness lemma below
quantifies over the clauses of `atMost`, it does not build the list.  That is the
whole reason the kernel-cost wall described in `H34/Encode.lean` does not apply.

**The sequential counter.**  `layered.py` calls PySAT's `seqcounter` three times —
the degree caps, the `force_max_deg` floor and the edge-count floor — so a Lean
encoder needs its own sequential counter, proved complete.  This is that counter
(Sinz 2005) and that proof.

The completeness statement is worth reading carefully, because its shape is what
makes the encoder composable.  It does **not** say "an assignment can be
extended"; it says: *if the caller has already defined the counter variable
`s i j` to mean "at least `j` of the first `i+1` literals are true", and at most
`k` of the literals are true, then every clause holds*.  The caller — the graph
being encoded — therefore defines all variables at once, and each cardinality
family is discharged by supplying its own prefix counts.  There is no extension
step to get wrong.
-/
import Mathlib

namespace H34

namespace Cnf

/-- A truth assignment to variables `0, 1, 2, …`. -/
abbrev Assign := ℕ → Bool

/-- Truth of a DIMACS literal: `v + 1` is variable `v`, `-(v + 1)` its negation.
The value at `0` is junk and never used — every literal this file produces comes
from `pos` or `neg`. -/
def litTrue (a : Assign) (l : ℤ) : Bool :=
  if 0 < l then a (l.toNat - 1) else !(a ((-l).toNat - 1))

/-- The positive literal of variable `v`. -/
def pos (v : ℕ) : ℤ := (v : ℤ) + 1

/-- The negative literal of variable `v`. -/
def neg (v : ℕ) : ℤ := -((v : ℤ) + 1)

@[simp] theorem litTrue_pos (a : Assign) (v : ℕ) : litTrue a (pos v) = a v := by
  simp [litTrue, pos]

@[simp] theorem litTrue_neg (a : Assign) (v : ℕ) : litTrue a (neg v) = !(a v) := by
  simp [litTrue, neg]

theorem litTrue_neg_lit {a : Assign} {l : ℤ} (hl : l ≠ 0) :
    litTrue a (-l) = !(litTrue a l) := by
  rcases lt_trichotomy l 0 with h | h | h
  · have h1 : (0 : ℤ) < -l := by omega
    have h2 : ¬ (0 : ℤ) < l := by omega
    simp only [litTrue, h1, h2, if_pos, if_neg, not_false_iff, neg_neg, Bool.not_not]
  · exact absurd h hl
  · have h1 : ¬ (0 : ℤ) < -l := by omega
    simp only [litTrue, h, h1, if_pos, if_neg, not_false_iff, neg_neg]

/-- A clause is true when one of its literals is. -/
def clauseTrue (a : Assign) (c : List ℤ) : Bool := c.any (litTrue a)

theorem clauseTrue_of_mem {a : Assign} {c : List ℤ} {l : ℤ} (hl : l ∈ c)
    (h : litTrue a l = true) : clauseTrue a c = true :=
  List.any_eq_true.mpr ⟨l, hl, h⟩

/-- `a` satisfies `f`. -/
def Sat (a : Assign) (f : List (List ℤ)) : Prop := ∀ c ∈ f, clauseTrue a c = true

/-- No assignment satisfies `f`.  This is what an LRAT refutation of the emitted
DIMACS establishes. -/
def Unsat (f : List (List ℤ)) : Prop := ∀ a, ¬ Sat a f

theorem Sat.append {a : Assign} {f g : List (List ℤ)} (hf : Sat a f) (hg : Sat a g) :
    Sat a (f ++ g) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hf c h
  · exact hg c h

/-! ### Counting true literals -/

/-- How many literals of `L` are true under `a`. -/
def countTrue (a : Assign) (L : List ℤ) : ℕ := (L.filter (fun l => litTrue a l)).length

@[simp] theorem countTrue_nil (a : Assign) : countTrue a [] = 0 := rfl

theorem countTrue_append (a : Assign) (L M : List ℤ) :
    countTrue a (L ++ M) = countTrue a L + countTrue a M := by
  simp [countTrue, List.filter_append]

theorem countTrue_cons_true {a : Assign} {l : ℤ} {L : List ℤ} (h : litTrue a l = true) :
    countTrue a (l :: L) = countTrue a L + 1 := by
  simp [countTrue, List.filter_cons, h]

theorem countTrue_cons_false {a : Assign} {l : ℤ} {L : List ℤ} (h : litTrue a l = false) :
    countTrue a (l :: L) = countTrue a L := by
  simp [countTrue, List.filter_cons, h]

theorem countTrue_singleton_true {a : Assign} {l : ℤ} (h : litTrue a l = true) :
    countTrue a [l] = 1 := by simp [countTrue, h]

theorem countTrue_singleton_false {a : Assign} {l : ℤ} (h : litTrue a l = false) :
    countTrue a [l] = 0 := by simp [countTrue, h]

theorem countTrue_le_of_prefix {a : Assign} {L M : List ℤ} (h : L <+: M) :
    countTrue a L ≤ countTrue a M := by
  obtain ⟨t, rfl⟩ := h
  rw [countTrue_append]
  omega

theorem countTrue_take_le (a : Assign) (L : List ℤ) (i : ℕ) :
    countTrue a (L.take i) ≤ countTrue a L :=
  countTrue_le_of_prefix (List.take_prefix i L)

theorem countTrue_take_mono {a : Assign} {L : List ℤ} {i j : ℕ} (h : i ≤ j) :
    countTrue a (L.take i) ≤ countTrue a (L.take j) := by
  have hrw : L.take i = (L.take j).take i := by
    rw [List.take_take, Nat.min_eq_left h]
  rw [hrw]
  exact countTrue_take_le a _ i

/-- One more literal changes the prefix count by at most one, and by exactly one
when it is true.  This is the step the counter's induction runs on. -/
theorem countTrue_take_succ (a : Assign) (L : List ℤ) {i : ℕ} (hi : i < L.length) :
    countTrue a (L.take (i + 1))
      = countTrue a (L.take i) + (if litTrue a (L.getD i 0) = true then 1 else 0) := by
  have hd : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
  rw [hd]
  have hsplit : L.take (i + 1) = L.take i ++ [L[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    rfl
  rw [hsplit, countTrue_append]
  by_cases h : litTrue a L[i] = true
  · rw [countTrue_singleton_true h, if_pos h]
  · simp only [Bool.not_eq_true] at h
    rw [countTrue_singleton_false h, if_neg (by simp [h])]

/-! ### Sinz's sequential counter -/

/-- The clauses the counter contributes at position `i`.  `s i j` is the variable
meaning "at least `j` of the first `i + 1` literals are true".

The four families are Sinz's: a true literal starts a chain (`[-x, s i 1]`), a
chain persists (`[¬s (i-1) j, s i j]`), a true literal advances a chain
(`[-x, ¬s (i-1) j, s i (j+1)]`), and a true literal on top of a full chain is
forbidden (`[-x, ¬s (i-1) k]`).  For `k = 0` the only clause is `[-x]`. -/
def rowClauses (s : ℕ → ℕ → ℕ) (k : ℕ) (L : List ℤ) (i : ℕ) : List (List ℤ) :=
  if k = 0 then [[-(L.getD i 0)]]
  else
    [-(L.getD i 0), pos (s i 1)] ::
      (if i = 0 then []
        else
          ((List.range k).map fun j => [neg (s (i - 1) (j + 1)), pos (s i (j + 1))]) ++
          ((List.range (k - 1)).map fun j =>
            [-(L.getD i 0), neg (s (i - 1) (j + 1)), pos (s i (j + 2))]) ++
          [[-(L.getD i 0), neg (s (i - 1) k)]])

/-- At most `k` of `L` are true. -/
def atMost (s : ℕ → ℕ → ℕ) (k : ℕ) (L : List ℤ) : List (List ℤ) :=
  (List.range L.length).flatMap (rowClauses s k L)

/-- The counter variables hold the prefix counts.  This is what the caller has to
arrange, and `atMost_complete` is then unconditional. -/
def CounterSpec (a : Assign) (s : ℕ → ℕ → ℕ) (k : ℕ) (L : List ℤ) : Prop :=
  ∀ i j, i < L.length → 1 ≤ j → j ≤ k →
    a (s i j) = decide (j ≤ countTrue a (L.take (i + 1)))

/-- The five shapes a clause of `rowClauses` can have.  Peeling the `if`s once,
here, keeps the completeness proof a case analysis on shapes rather than on the
definition's control flow. -/
theorem mem_rowClauses {s : ℕ → ℕ → ℕ} {k : ℕ} {L : List ℤ} {i : ℕ} {c : List ℤ}
    (hc : c ∈ rowClauses s k L i) :
    (k = 0 ∧ c = [-(L.getD i 0)]) ∨
    (c = [-(L.getD i 0), pos (s i 1)]) ∨
    (∃ j, j < k ∧ 1 ≤ i ∧ c = [neg (s (i - 1) (j + 1)), pos (s i (j + 1))]) ∨
    (∃ j, j < k - 1 ∧ 1 ≤ i ∧
      c = [-(L.getD i 0), neg (s (i - 1) (j + 1)), pos (s i (j + 2))]) ∨
    (1 ≤ i ∧ c = [-(L.getD i 0), neg (s (i - 1) k)]) := by
  unfold rowClauses at hc
  by_cases hk : k = 0
  · rw [if_pos hk] at hc
    exact Or.inl ⟨hk, by simpa using hc⟩
  · rw [if_neg hk] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Or.inr (Or.inl rfl)
    · by_cases hi : i = 0
      · rw [if_pos hi] at hc
        exact absurd hc (by simp)
      · rw [if_neg hi] at hc
        rcases List.mem_append.mp hc with hc | hc
        · rcases List.mem_append.mp hc with hc | hc
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
            exact Or.inr (Or.inr (Or.inl ⟨j, List.mem_range.mp hj, by omega, rfl⟩))
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, List.mem_range.mp hj, by omega, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by simpa using hc⟩)))

/-- **Completeness of the sequential counter.**  If the counter variables hold the
prefix counts and at most `k` literals are true, every clause of `atMost` holds.

Soundness — that the clauses *force* at most `k` — is deliberately not proved: it
is not needed.  The refutation is what rules configurations out; the encoder only
has to be complete, or an UNSAT would not mean "no graph". -/
theorem atMost_complete {a : Assign} {s : ℕ → ℕ → ℕ} {k : ℕ} {L : List ℤ}
    (hL : ∀ l ∈ L, l ≠ 0) (hs : CounterSpec a s k L) (hk : countTrue a L ≤ k) :
    Sat a (atMost s k L) := by
  intro c hc
  rw [atMost, List.mem_flatMap] at hc
  obtain ⟨i, hi, hci⟩ := hc
  rw [List.mem_range] at hi
  have hx0 : L.getD i 0 ≠ 0 := by
    rw [List.getD_eq_getElem _ _ hi]
    exact hL _ (List.getElem_mem hi)
  have hnegx : litTrue a (-(L.getD i 0)) = !(litTrue a (L.getD i 0)) := litTrue_neg_lit hx0
  have hstep := countTrue_take_succ a L hi
  have hprefix : countTrue a (L.take (i + 1)) ≤ k :=
    le_trans (countTrue_take_le a L _) hk
  have hval : ∀ j, 1 ≤ j → j ≤ k → (a (s i j) = true ↔ j ≤ countTrue a (L.take (i + 1))) := by
    intro j h1 h2
    rw [hs i j hi h1 h2, decide_eq_true_eq]
  have hvalprev : ∀ j, 1 ≤ i → 1 ≤ j → j ≤ k →
      (a (s (i - 1) j) = true ↔ j ≤ countTrue a (L.take i)) := by
    intro j hi1 h1 h2
    rw [hs (i - 1) j (by omega) h1 h2, decide_eq_true_eq]
    have hik : i - 1 + 1 = i := by omega
    rw [hik]
  -- if the literal at `i` is false, every clause that mentions it is satisfied by it
  have hfalse : litTrue a (L.getD i 0) = false → litTrue a (-(L.getD i 0)) = true := by
    intro h; rw [hnegx, h]; rfl
  rcases mem_rowClauses hci with ⟨hk0, rfl⟩ | rfl | ⟨j, hj, hi1, rfl⟩ | ⟨j, hj, hi1, rfl⟩ |
    ⟨hi1, rfl⟩
  · -- `k = 0`: no literal can be true at all
    refine clauseTrue_of_mem (by simp) (hfalse ?_)
    subst hk0
    by_contra hcon
    simp only [Bool.not_eq_false] at hcon
    have : 1 ≤ countTrue a (L.take (i + 1)) := by rw [hstep, if_pos hcon]; omega
    omega
  · -- `[-x, s i 1]`
    by_cases hxi : litTrue a (L.getD i 0) = true
    · have hk1 : 1 ≤ k := by
        by_contra hcon
        have : 1 ≤ countTrue a (L.take (i + 1)) := by rw [hstep, if_pos hxi]; omega
        omega
      refine clauseTrue_of_mem (show pos (s i 1) ∈ _ by simp) ?_
      rw [litTrue_pos, hval 1 le_rfl hk1, hstep, if_pos hxi]
      omega
    · simp only [Bool.not_eq_true] at hxi
      exact clauseTrue_of_mem (by simp) (hfalse hxi)
  · -- chain persistence: does not mention the literal at all
    by_cases hprev : a (s (i - 1) (j + 1)) = true
    · refine clauseTrue_of_mem (show pos (s i (j + 1)) ∈ _ by simp) ?_
      rw [litTrue_pos, hval (j + 1) (by omega) (by omega)]
      exact le_trans ((hvalprev (j + 1) hi1 (by omega) (by omega)).mp hprev)
        (countTrue_take_mono (by omega))
    · simp only [Bool.not_eq_true] at hprev
      refine clauseTrue_of_mem (show neg (s (i - 1) (j + 1)) ∈ _ by simp) ?_
      simp [hprev]
  · -- a true literal advances the chain
    by_cases hxi : litTrue a (L.getD i 0) = true
    · by_cases hprev : a (s (i - 1) (j + 1)) = true
      · refine clauseTrue_of_mem (show pos (s i (j + 2)) ∈ _ by simp) ?_
        rw [litTrue_pos, hval (j + 2) (by omega) (by omega)]
        have hp := (hvalprev (j + 1) hi1 (by omega) (by omega)).mp hprev
        rw [hstep, if_pos hxi]
        omega
      · simp only [Bool.not_eq_true] at hprev
        refine clauseTrue_of_mem (show neg (s (i - 1) (j + 1)) ∈ _ by simp) ?_
        simp [hprev]
    · simp only [Bool.not_eq_true] at hxi
      exact clauseTrue_of_mem (by simp) (hfalse hxi)
  · -- a true literal on a full chain is impossible
    by_cases hxi : litTrue a (L.getD i 0) = true
    · have hk1 : 1 ≤ k := by
        by_contra hcon
        have : 1 ≤ countTrue a (L.take (i + 1)) := by rw [hstep, if_pos hxi]; omega
        omega
      have hnot : a (s (i - 1) k) = false := by
        by_contra hcon
        simp only [Bool.not_eq_false] at hcon
        have hp := (hvalprev k hi1 hk1 le_rfl).mp hcon
        have h2 : countTrue a (L.take (i + 1)) = countTrue a (L.take i) + 1 := by
          rw [hstep, if_pos hxi]
        omega
      refine clauseTrue_of_mem (show neg (s (i - 1) k) ∈ _ by simp) ?_
      simp [hnot]
    · simp only [Bool.not_eq_true] at hxi
      exact clauseTrue_of_mem (by simp) (hfalse hxi)

/-! ### At least `k`, by negation

PySAT's `atleast` is documented as `atmost` on the negated literals, and so is
this.  It is **not** what the encoder uses — see `atLeastSeq` below for why — but
it is three lines and it is the version that needs no new counter proof. -/

/-- At least `k` of `L` are true. -/
def atLeast (s : ℕ → ℕ → ℕ) (k : ℕ) (L : List ℤ) : List (List ℤ) :=
  atMost s (L.length - k) (L.map (fun l => -l))

theorem countTrue_map_neg {a : Assign} {L : List ℤ} (hL : ∀ l ∈ L, l ≠ 0) :
    countTrue a (L.map (fun l => -l)) + countTrue a L = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ 0 := hL x (by simp)
    have ih' := ih (fun l hl => hL l (by simp [hl]))
    have hneg : litTrue a (-x) = !(litTrue a x) := litTrue_neg_lit hx
    rw [List.map_cons, List.length_cons]
    by_cases h : litTrue a x = true
    · have hnx : litTrue a (-x) = false := by rw [hneg, h]; rfl
      rw [countTrue_cons_false hnx, countTrue_cons_true h]
      omega
    · simp only [Bool.not_eq_true] at h
      have hnx : litTrue a (-x) = true := by rw [hneg, h]; rfl
      rw [countTrue_cons_true hnx, countTrue_cons_false h]
      omega

/-- **Completeness of the at-least counter.** -/
theorem atLeast_complete {a : Assign} {s : ℕ → ℕ → ℕ} {k : ℕ} {L : List ℤ}
    (hL : ∀ l ∈ L, l ≠ 0)
    (hs : CounterSpec a s (L.length - k) (L.map (fun l => -l)))
    (hk : k ≤ countTrue a L) :
    Sat a (atLeast s k L) := by
  refine atMost_complete ?_ hs ?_
  · intro l hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    have := hL m hm
    omega
  · have := countTrue_map_neg (a := a) hL
    omega

/-! ### At least `k`, directly

`atLeast` above costs `|L| · (|L| - k)` counter variables.  For the edge-count
floor — `71` true out of `1261` edge literals — that is 1.5 M variables and 3 M
clauses, against the **84 490** auxiliary variables PySAT's `seqcounter` actually
emits for the same constraint (measured).  The documented "atleast is atmost on
the negated literals" is not what PySAT does at this bound: it runs the counter
*forwards* to `k` and asserts the top cell, which costs `|L| · k`.  So does this.

The clauses are the converse implications of `atMost`'s.  `s i j` may hold only
because `s (i-1) j` already held, or because `x i` is true on top of
`s (i-1) (j-1)`; asserting `s (|L|-1) k` then forces `k` literals true.  Row `0`
is the base case: `s 0 1` needs `x 0`, and `s 0 j` is impossible for `j ≥ 2`. -/

/-- The clauses the at-least counter contributes at row `i`. -/
def geRowClauses (s : ℕ → ℕ → ℕ) (k : ℕ) (L : List ℤ) (i : ℕ) : List (List ℤ) :=
  if i = 0 then
    (if 1 ≤ k then [[neg (s 0 1), L.getD 0 0]] else []) ++
      ((List.range (k - 1)).map fun j => [neg (s 0 (j + 2))])
  else
    (if 1 ≤ k then [[neg (s i 1), pos (s (i - 1) 1), L.getD i 0]] else []) ++
      ((List.range (k - 1)).flatMap fun j =>
        [[neg (s i (j + 2)), pos (s (i - 1) (j + 2)), L.getD i 0],
          [neg (s i (j + 2)), pos (s (i - 1) (j + 2)), pos (s (i - 1) (j + 1))]])

/-- At least `k` of `L` are true, at `|L| · k` counter variables. -/
def atLeastSeq (s : ℕ → ℕ → ℕ) (k : ℕ) (L : List ℤ) : List (List ℤ) :=
  (List.range L.length).flatMap (geRowClauses s k L) ++ [[pos (s (L.length - 1) k)]]

theorem countTrue_le_length (a : Assign) (L : List ℤ) : countTrue a L ≤ L.length :=
  List.length_filter_le _ _

theorem countTrue_take_le_succ (a : Assign) (L : List ℤ) {i : ℕ} (hi : i < L.length) :
    countTrue a (L.take (i + 1)) ≤ countTrue a (L.take i) + 1 := by
  rw [countTrue_take_succ a L hi]
  split <;> omega

theorem countTrue_take_one (a : Assign) {L : List ℤ} (hL : 0 < L.length) :
    countTrue a (L.take 1) = if litTrue a (L.getD 0 0) = true then 1 else 0 := by
  have h := countTrue_take_succ a L (i := 0) hL
  simpa using h

/-- **Completeness of the direct at-least counter.**  Same contract as
`atMost_complete`: the caller has already defined `s i j` to hold the prefix
counts, and at least `k` literals are true. -/
theorem atLeastSeq_complete {a : Assign} {s : ℕ → ℕ → ℕ} {k : ℕ} {L : List ℤ}
    (hk1 : 1 ≤ k) (hs : CounterSpec a s k L) (hk : k ≤ countTrue a L) :
    Sat a (atLeastSeq s k L) := by
  have hlen : 0 < L.length := lt_of_lt_of_le hk1 (le_trans hk (countTrue_le_length a L))
  intro c hc
  rw [atLeastSeq, List.mem_append] at hc
  rcases hc with hc | hc
  · -- the rows
    rw [List.mem_flatMap] at hc
    obtain ⟨i, hi, hci⟩ := hc
    rw [List.mem_range] at hi
    -- `s i j` is true exactly when the prefix count reaches `j`
    have hstep := countTrue_take_succ a L hi
    have hsucc := countTrue_take_le_succ a L hi
    rw [geRowClauses] at hci
    by_cases hi0 : i = 0
    · -- row `0`
      rw [if_pos hi0, if_pos hk1] at hci
      rcases List.mem_append.mp hci with hc | hc
      · rw [List.mem_singleton] at hc
        subst hc
        by_cases h1 : a (s 0 1) = true
        · refine clauseTrue_of_mem (List.mem_cons_of_mem _ (List.mem_singleton_self _)) ?_
          rw [hs 0 1 hlen le_rfl hk1] at h1
          simp only [decide_eq_true_eq] at h1
          rw [countTrue_take_one a hlen] at h1
          rcases Bool.eq_false_or_eq_true (litTrue a (L.getD 0 0)) with hx | hx
          · exact hx
          · rw [hx] at h1
            simp at h1
        · refine clauseTrue_of_mem (List.mem_cons_self ..) ?_
          simp only [litTrue_neg, Bool.not_eq_true']
          simpa using h1
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
        rw [List.mem_range] at hj
        refine clauseTrue_of_mem (List.mem_singleton_self _) ?_
        simp only [litTrue_neg, Bool.not_eq_true']
        rw [hs 0 (j + 2) hlen (by omega) (by omega)]
        simp only [decide_eq_false_iff_not, not_le]
        rw [countTrue_take_one a hlen]
        split <;> omega
    · -- row `i ≥ 1`
      rw [if_neg hi0, if_pos hk1] at hci
      have him : i - 1 < L.length := by omega
      have hi1 : i - 1 + 1 = i := by omega
      rcases List.mem_append.mp hci with hc | hc
      · rw [List.mem_singleton] at hc
        subst hc
        by_cases h1 : a (s i 1) = true
        · rw [hs i 1 hi le_rfl hk1] at h1
          simp only [decide_eq_true_eq] at h1
          rcases Bool.eq_false_or_eq_true (litTrue a (L.getD i 0)) with hx | hx
          · exact clauseTrue_of_mem
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) hx
          · have hstep' : countTrue a (L.take (i + 1)) = countTrue a (L.take i) := by
              rw [hstep, hx]; simp
            refine clauseTrue_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
            rw [litTrue_pos, hs (i - 1) 1 him le_rfl hk1, hi1]
            simp only [decide_eq_true_eq]
            omega
        · refine clauseTrue_of_mem (List.mem_cons_self ..) ?_
          simp only [litTrue_neg, Bool.not_eq_true']
          simpa using h1
      · rw [List.mem_flatMap] at hc
        obtain ⟨j, hj, hcj⟩ := hc
        rw [List.mem_range] at hj
        rcases List.mem_cons.mp hcj with rfl | hcj
        · -- `s i (j+2) → s (i-1) (j+2) ∨ x i`
          by_cases h1 : a (s i (j + 2)) = true
          · rw [hs i (j + 2) hi (by omega) (by omega)] at h1
            simp only [decide_eq_true_eq] at h1
            rcases Bool.eq_false_or_eq_true (litTrue a (L.getD i 0)) with hx | hx
            · exact clauseTrue_of_mem
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) hx
            · have hstep' : countTrue a (L.take (i + 1)) = countTrue a (L.take i) := by
                rw [hstep, hx]; simp
              refine clauseTrue_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
              rw [litTrue_pos, hs (i - 1) (j + 2) him (by omega) (by omega), hi1]
              simp only [decide_eq_true_eq]
              omega
          · refine clauseTrue_of_mem (List.mem_cons_self ..) ?_
            simp only [litTrue_neg, Bool.not_eq_true']
            simpa using h1
        · -- `s i (j+2) → s (i-1) (j+2) ∨ s (i-1) (j+1)`
          rw [List.mem_singleton] at hcj
          subst hcj
          by_cases h1 : a (s i (j + 2)) = true
          · rw [hs i (j + 2) hi (by omega) (by omega)] at h1
            simp only [decide_eq_true_eq] at h1
            refine clauseTrue_of_mem
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_
            rw [litTrue_pos, hs (i - 1) (j + 1) him (by omega) (by omega), hi1]
            simp only [decide_eq_true_eq]
            omega
          · refine clauseTrue_of_mem (List.mem_cons_self ..) ?_
            simp only [litTrue_neg, Bool.not_eq_true']
            simpa using h1
  · -- the assertion `s (|L|-1) k`
    rw [List.mem_singleton] at hc
    subst hc
    refine clauseTrue_of_mem (List.mem_singleton_self _) ?_
    have hL1 : L.length - 1 + 1 = L.length := by omega
    rw [litTrue_pos, hs (L.length - 1) k (by omega) hk1 le_rfl, hL1, List.take_length]
    simpa using hk

end Cnf

end H34
