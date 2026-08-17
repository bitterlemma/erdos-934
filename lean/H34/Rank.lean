/-
Erdős problem #934 — ranking a finite set by a numeric key.

Step 4 of `exists_canonical` (H34/Canonical.lean) has to turn "sort each layer by
least-index parent" into an actual function.  This file is that sort and nothing
else: no graphs appear.  `rankIn s K v` counts the elements of `s` whose key is
smaller than `v`'s, which is the position `v` occupies once `s` is sorted by `K`.

Three facts are needed downstream and all three are proved here:

* `rankIn_lt_card` — the rank stays inside `[0, |s|)`, so the layers land in
  contiguous blocks of the right sizes;
* `rankIn_injOn` — the rank is injective as soon as the key is, which is why the
  key carries a tiebreak;
* `key_le_of_rankIn_le` — a smaller rank forces a key that is no larger.  This is
  the direction the symmetry breaking rests on: it is what turns "sorted by least
  parent" into `CanonicalLayout.minParentMono`.

The keys are `ℕ`-valued rather than valued in a general linear order because the
caller needs a lexicographic pair (least parent, tiebreak) and `κ v * M + τ v`
with `τ < M` is a lex order that `Nat.div`/`Nat.mod` decode for free — see
`lex_lt_of_fst_lt` and `fst_le_of_lex_le`.
-/
import Mathlib

namespace H34
namespace Rank

variable {α : Type*} {s : Finset α} {K : α → ℕ} {u v w : α}

/-- Position of `v` in `s` when `s` is sorted by `K`. -/
def rankIn (s : Finset α) (K : α → ℕ) (v : α) : ℕ :=
  (s.filter fun w => K w < K v).card

/-- The rank is strictly monotone in the key. -/
theorem rankIn_lt_rankIn (hv : v ∈ s) (h : K v < K w) : rankIn s K v < rankIn s K w := by
  refine Finset.card_lt_card (Finset.ssubset_def.mpr ⟨fun x hx => ?_, fun hsub => ?_⟩)
  · simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩
  · have := hsub (Finset.mem_filter.mpr ⟨hv, h⟩)
    simp only [Finset.mem_filter, lt_self_iff_false, and_false] at this

/-- The contrapositive, which is the form the symmetry-breaking constraint takes:
sitting earlier in the sorted order means having a key that is no larger. -/
theorem key_le_of_rankIn_le (hw : w ∈ s) (h : rankIn s K v ≤ rankIn s K w) : K v ≤ K w := by
  by_contra hcon
  exact absurd h (not_le.mpr (rankIn_lt_rankIn hw (not_le.mp hcon)))

/-- The rank of an element of `s` is a valid index into `s`. -/
theorem rankIn_lt_card (hv : v ∈ s) : rankIn s K v < s.card := by
  classical
  have hsub : s.filter (fun w => K w < K v) ⊆ s.erase v := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    refine Finset.mem_erase.mpr ⟨?_, hx.1⟩
    rintro rfl
    exact absurd hx.2 (lt_irrefl _)
  have h1 : rankIn s K v ≤ (s.erase v).card := Finset.card_le_card hsub
  have h2 : (s.erase v).card = s.card - 1 := Finset.card_erase_of_mem hv
  have h3 : 1 ≤ s.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

/-- Equal ranks force equal keys. -/
theorem key_eq_of_rankIn_eq (hv : v ∈ s) (hw : w ∈ s) (h : rankIn s K v = rankIn s K w) :
    K v = K w :=
  le_antisymm (key_le_of_rankIn_le hw h.le) (key_le_of_rankIn_le hv h.ge)

/-- The rank is injective on `s` whenever the key is. -/
theorem rankIn_injOn (hK : ∀ a ∈ s, ∀ b ∈ s, K a = K b → a = b) :
    ∀ a ∈ s, ∀ b ∈ s, rankIn s K a = rankIn s K b → a = b :=
  fun a ha b hb h => hK a ha b hb (key_eq_of_rankIn_eq ha hb h)

/-! ### Lexicographic keys packed into `ℕ`

`κ v * M + τ v` with `τ v < M` orders first by `κ` and then by `τ`.  Only the two
directions the caller uses are proved. -/

/-- The tiebreak decides only when the primary keys agree: a larger packed key
forces a primary key that is no smaller. -/
theorem fst_le_of_lex_le {κ τ : α → ℕ} {M : ℕ} (hτ : ∀ a, τ a < M)
    (h : κ v * M + τ v ≤ κ w * M + τ w) : κ v ≤ κ w := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hτ v)
  have hv : (κ v * M + τ v) / M = κ v := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (hτ v)]
    omega
  have hw : (κ w * M + τ w) / M = κ w := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (hτ w)]
    omega
  calc κ v = (κ v * M + τ v) / M := hv.symm
    _ ≤ (κ w * M + τ w) / M := Nat.div_le_div_right h
    _ = κ w := hw

/-- Packed keys are injective when the tiebreak is. -/
theorem lex_injective {κ τ : α → ℕ} {M : ℕ} (hτ : ∀ a, τ a < M)
    (hinj : τ v = τ w → v = w) (h : κ v * M + τ v = κ w * M + τ w) : v = w := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hτ v)
  have hv : (κ v * M + τ v) % M = τ v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (hτ v)
  have hw : (κ w * M + τ w) % M = τ w := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (hτ w)
  exact hinj (by rw [← hv, ← hw, h])

end Rank
end H34
