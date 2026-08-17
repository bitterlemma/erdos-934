/-
Erdős problem #934 — CNF lemmas the completeness proof needs and `Cnf.lean` does
not have.

This file exists for an organisational reason rather than a mathematical one.  The
lemma below belongs in `H34/Cnf.lean`; it was split out to keep two concurrent
lines of work off the same file, and an extra import costs nothing.  It can be
folded back into `Cnf.lean` at any time.
-/
import H34.Cnf

namespace H34

namespace Cnf

/-- Two assignments that agree on a list's literals count it the same.

`Complete.lean` needs this because the counter cells cannot be defined from the
assignment they are part of — that would be circular — so they are defined from
an edge-only assignment instead.  `CounterSpec` is stated about the full
assignment, and this lemma is what moves the prefix counts between the two. -/
theorem countTrue_congr {a b : Assign} {L : List ℤ}
    (h : ∀ l ∈ L, litTrue a l = litTrue b l) : countTrue a L = countTrue b L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : litTrue a x = litTrue b x := h x (by simp)
    have ih' := ih fun l hl => h l (by simp [hl])
    by_cases hb : litTrue a x = true
    · rw [countTrue_cons_true hb, countTrue_cons_true (hx ▸ hb), ih']
    · simp only [Bool.not_eq_true] at hb
      rw [countTrue_cons_false hb, countTrue_cons_false (hx ▸ hb), ih']

/-- **Counting a mapped literal list is counting the source list.**  Every
cardinality family of the encoder builds its literals by mapping some index list
(neighbours, edge pairs), so this is the step that turns "how many literals are
true" into "how many indices satisfy the predicate" — the list-side half of the
counting bridge. -/
theorem countTrue_map {α : Type*} {a : Assign} {L : List α} {f : α → ℤ} {q : α → Bool}
    (h : ∀ x ∈ L, litTrue a (f x) = q x) :
    countTrue a (L.map f) = (L.filter q).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : litTrue a (f x) = q x := h x (by simp)
    have ih' := ih fun y hy => h y (by simp [hy])
    rw [List.map_cons, List.filter_cons]
    by_cases hq : q x = true
    · rw [countTrue_cons_true (by rw [hx, hq]), if_pos hq, List.length_cons, ih']
    · simp only [Bool.not_eq_true] at hq
      rw [countTrue_cons_false (by rw [hx, hq]), if_neg (by simp [hq]), ih']

end Cnf

end H34
