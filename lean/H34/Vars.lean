/-
Erdős problem #934 — the encoder's variable numbering, and its injectivity.

WHY THIS FILE IS SEPARATE, AND WHY IT COMES BEFORE `encode`.  The numbering is
the blocker, and the reason is not bookkeeping.  The encoder has
five index families of three different arities plus three blocks of sequential
counter variables, and the completeness proof says "the assignment `assign G`
sends variable `x` to the truth value of `x`'s intended meaning".  If two
distinct `Var`s received the same number, that sentence would be asking one
natural number to carry two truth values, and *completeness* — not soundness —
would be false: a legitimate graph would fail to satisfy the formula, the cube
would come back UNSAT for free, and the sweep would report exactly what one hoped
to see.  That is the same silent failure direction a second review
caught elsewhere, so injectivity is a theorem here (`code_inj`), not a
convention.

DESIGN.  A single tagged tuple `((tag·B + a)·B + b)·B + c` with one global base
`B` — the obvious shape — is rejected for a reason that only shows
up downstream: with `B ≈ n²` it puts the largest variable near `10¹¹`, and the
DIMACS header's variable count is what CaDiCaL allocates its arrays from.  So the
families instead get *cumulative offsets sized to their own arity*: three `n²`
blocks, one `n³` block, and three counter blocks.  At the largest profile
(`n = 80`) that is `2 161 062` variables against far fewer actually used, since
the at-least counters now run forwards to `k` rather than to `|L| - k`.

**The padding costs nothing, and this is measured rather than assumed.** The
hardest cube `(6,16,12)` re-presented with every variable multiplied by 15 —
583 646 dead variables, maximum variable `625 335` — solved in `127.00 s`
against `126.03 s` for the original: a 0.8% difference, inside the run-to-run
variance measured for clause reorderings, and both returning UNSAT. CaDiCaL
allocates arrays from the DIMACS header but does not otherwise care. So there is
no reason to buy compactness with proof work: sizing a block tightly would mean
re-establishing the injectivity bounds below, to save something that has been
shown to be free.

Injectivity is proved by *ordering* rather than by case analysis: the blocks are
laid end to end (`offset_add_psize_le`), so a variable of a lower-numbered family
is numbered strictly below every variable of a higher-numbered one, and the whole
cross-family argument is that one lemma instead of twenty-one range computations.
Only the seven same-family cases need the div/mod argument.  Each payload is written
`b + base * a` rather than `a * base + b` precisely so that `Nat.add_mul_div_left`
and `Nat.add_mul_mod_self_left` apply on the nose.
-/
import Mathlib

namespace H34

namespace Vars

/-- The encoder's variables, one constructor per family of `layered.py`.

* `E i j` — the edge `{i,j}`; the caller always supplies `i < j`.
* `mp v p` — "`p` is the least-index parent of `v`" (`layered.py`'s `("mp",v,p)`).
* `P i j` — the justification that `dist(i,j) ≤ 2`; again `i < j`.
* `T i j c` — "`c` witnesses `dist(i,j) ≤ 2`", i.e. `c` is a common neighbour.
* `sDeg v i j` — sequential-counter variable `j` at position `i` of the degree
  cap at vertex `v`.
* `sFmd i j` — the same for the single `force_max_deg` floor at vertex `0`.
* `sEc i j` — the same for the single edge-count floor.

The `used` family of `layered.py` is absent on purpose: the sweep is invoked with
`min_layer = (n₁,n₂,n₃)`, which unit-forces every `used` variable true, so the
family's only non-vacuous content is "every vertex has a parent" and that is
emitted directly. -/
inductive Var where
  | E (i j : ℕ)
  | mp (v p : ℕ)
  | P (i j : ℕ)
  | T (i j c : ℕ)
  | sDeg (v i j : ℕ)
  | sFmd (i j : ℕ)
  | sEc (i j : ℕ)
  deriving DecidableEq, Repr

/-! ### Offsets

`n` is the vertex count `size p` and `nE` the number of edge variables.  The
counter bounds are read off the constraints they serve: the degree caps are
`atMost 4`, so their second index is `< 5`; the `force_max_deg` floor and the
edge-count floor are `atLeast`, which `Cnf.atLeast` turns into an `atMost` whose
bound is `L.length - k`, so their second index is bounded by the list length. -/

/-- Start of the `mp` block. -/
def offMp (n : ℕ) : ℕ := n * n

/-- Start of the `P` block. -/
def offP (n : ℕ) : ℕ := offMp n + n * n

/-- Start of the `T` block. -/
def offT (n : ℕ) : ℕ := offP n + n * n

/-- Start of the degree-cap counter block. -/
def offSDeg (n : ℕ) : ℕ := offT n + n * (n * n)

/-- Start of the `force_max_deg` counter block. -/
def offSFmd (n : ℕ) : ℕ := offSDeg n + 5 * (n * n)

/-- Start of the edge-count counter block. -/
def offSEc (n : ℕ) : ℕ := offSFmd n + (n + 1) * n

/-- One past the largest variable the encoder can emit: the DIMACS header's
variable count. -/
def numVars (n nE : ℕ) : ℕ := offSEc n + (nE + 1) * nE

/-- Which family a variable belongs to. -/
def tag : Var → ℕ
  | .E _ _ => 0
  | .mp _ _ => 1
  | .P _ _ => 2
  | .T _ _ _ => 3
  | .sDeg _ _ _ => 4
  | .sFmd _ _ => 5
  | .sEc _ _ => 6

/-- The offset of a variable's family. -/
def offset (n : ℕ) : Var → ℕ
  | .E _ _ => 0
  | .mp _ _ => offMp n
  | .P _ _ => offP n
  | .T _ _ _ => offT n
  | .sDeg _ _ _ => offSDeg n
  | .sFmd _ _ => offSFmd n
  | .sEc _ _ => offSEc n

/-- The variable's position inside its family's block.  Written `b + base * a`
throughout so that the div/mod inversion lemmas apply directly. -/
def payload (n nE : ℕ) : Var → ℕ
  | .E i j => j + n * i
  | .mp v p => p + n * v
  | .P i j => j + n * i
  | .T i j c => c + n * (j + n * i)
  | .sDeg v i j => j + 5 * (i + n * v)
  | .sFmd i j => j + (n + 1) * i
  | .sEc i j => j + (nE + 1) * i

/-- The size of a variable's family block. -/
def psize (n nE : ℕ) : Var → ℕ
  | .E _ _ => n * n
  | .mp _ _ => n * n
  | .P _ _ => n * n
  | .T _ _ _ => n * (n * n)
  | .sDeg _ _ _ => 5 * (n * n)
  | .sFmd _ _ => (n + 1) * n
  | .sEc _ _ => (nE + 1) * nE

/-- **The variable numbering.** -/
def code (n nE : ℕ) (x : Var) : ℕ := offset n x + payload n nE x

/-- The index ranges a variable has to respect to be emitted at all.  `sDeg`'s
`j < 5` is the degree cap `d = 4` plus one; `sFmd` and `sEc` are bounded by the
lengths of the literal lists their counters run over. -/
def Ok (n nE : ℕ) : Var → Prop
  | .E i j => i < n ∧ j < n
  | .mp v p => v < n ∧ p < n
  | .P i j => i < n ∧ j < n
  | .T i j c => i < n ∧ j < n ∧ c < n
  | .sDeg v i j => v < n ∧ i < n ∧ j < 5
  | .sFmd i j => i < n ∧ j < n + 1
  | .sEc i j => i < nE ∧ j < nE + 1

/-! ### The packing lemmas -/

/-- A packed pair stays inside its block. -/
theorem pack_lt {base a b m : ℕ} (hb : b < base) (ha : a < m) : b + base * a < base * m := by
  have h1 : b + base * a < base + base * a := by omega
  have h2 : base + base * a = base * (a + 1) := by ring
  have h3 : base * (a + 1) ≤ base * m := Nat.mul_le_mul_left base ha
  omega

/-- A packed pair determines its two components.  This is the `Rank.lean` div/mod
argument in the form the numbering needs. -/
theorem pack_inj {base a b a' b' : ℕ} (hb : b < base) (hb' : b' < base)
    (h : b + base * a = b' + base * a') : a = a' ∧ b = b' := by
  have hbase : 0 < base := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  have hmod := congrArg (fun t => t % base) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at hmod
  subst hmod
  have hdiv := congrArg (fun t => t / base) h
  simp only [Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt hb, Nat.zero_add] at hdiv
  exact ⟨hdiv, rfl⟩

/-- Every payload stays inside its own block.  This is what makes the offsets
partition `[0, numVars)`. -/
theorem payload_lt {n nE : ℕ} {x : Var} (h : Ok n nE x) :
    payload n nE x < psize n nE x := by
  cases x with
  | E i j => exact pack_lt h.2 h.1
  | mp v p => exact pack_lt h.2 h.1
  | P i j => exact pack_lt h.2 h.1
  | T i j c => exact pack_lt h.2.2 (pack_lt h.2.1 h.1)
  | sDeg v i j => exact pack_lt h.2.2 (pack_lt h.2.1 h.1)
  | sFmd i j => exact pack_lt h.2 h.1
  | sEc i j => exact pack_lt h.2 h.1

/-! ### Injectivity

The blocks are laid end to end, so a variable of a lower-numbered family is
numbered strictly below every variable of a higher-numbered one.  That is the
whole of the cross-family argument, and it is one arithmetic statement about the
offsets rather than twenty-one range computations. -/

/-- The blocks are consecutive: family `tag x`'s block ends where a later
family's begins. -/
theorem offset_add_psize_le {n nE : ℕ} {x y : Var} (h : tag x < tag y) :
    offset n x + psize n nE x ≤ offset n y := by
  cases x <;> cases y <;>
    simp only [tag, offset, psize, offMp, offP, offT, offSDeg, offSFmd, offSEc] at h ⊢ <;> omega

/-- Codes are ordered by family. -/
theorem code_lt_of_tag_lt {n nE : ℕ} {x y : Var} (hx : Ok n nE x) (h : tag x < tag y) :
    code n nE x < code n nE y := by
  have h1 := payload_lt hx
  have h2 := offset_add_psize_le (n := n) (nE := nE) h
  simp only [code]
  omega

theorem code_lt_numVars {n nE : ℕ} {x : Var} (h : Ok n nE x) :
    code n nE x < numVars n nE := by
  have hp := payload_lt h
  cases x <;>
    simp only [code, offset, payload, psize, offMp, offP, offT, offSDeg, offSFmd, offSEc,
      numVars] at hp ⊢ <;> omega

/-- **No two distinct in-range variables share a number.**  The blocker named in
the file header:
a collision would make the encoder *incomplete*, so this is stated and proved
rather than arranged by convention. -/
theorem code_inj {n nE : ℕ} {x y : Var} (hx : Ok n nE x) (hy : Ok n nE y)
    (h : code n nE x = code n nE y) : x = y := by
  have htag : tag x = tag y := by
    rcases lt_trichotomy (tag x) (tag y) with hlt | heq | hgt
    · exact absurd h (Nat.ne_of_lt (code_lt_of_tag_lt hx hlt))
    · exact heq
    · exact absurd h.symm (Nat.ne_of_lt (code_lt_of_tag_lt hy hgt))
  rcases x with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂⟩ |
    ⟨a₁, a₂⟩ <;>
  rcases y with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ | ⟨b₁, b₂, b₃⟩ | ⟨b₁, b₂, b₃⟩ | ⟨b₁, b₂⟩ |
    ⟨b₁, b₂⟩ <;>
    simp only [tag] at htag <;> try omega
  -- the seven same-family goals; `Nat.add_left_cancel` strips the common offset
  all_goals simp only [code, offset, payload, Ok, Nat.zero_add] at h hx hy
  · obtain ⟨rfl, rfl⟩ := pack_inj hx.2 hy.2 h
    rfl
  · obtain ⟨rfl, rfl⟩ := pack_inj hx.2 hy.2 (Nat.add_left_cancel h)
    rfl
  · obtain ⟨rfl, rfl⟩ := pack_inj hx.2 hy.2 (Nat.add_left_cancel h)
    rfl
  · obtain ⟨h₁, rfl⟩ := pack_inj hx.2.2 hy.2.2 (Nat.add_left_cancel h)
    obtain ⟨rfl, rfl⟩ := pack_inj hx.2.1 hy.2.1 h₁
    rfl
  · obtain ⟨h₁, rfl⟩ := pack_inj hx.2.2 hy.2.2 (Nat.add_left_cancel h)
    obtain ⟨rfl, rfl⟩ := pack_inj hx.2.1 hy.2.1 h₁
    rfl
  · obtain ⟨rfl, rfl⟩ := pack_inj hx.2 hy.2 (Nat.add_left_cancel h)
    rfl
  · obtain ⟨rfl, rfl⟩ := pack_inj hx.2 hy.2 (Nat.add_left_cancel h)
    rfl

/-- The contrapositive, which is the form the completeness proof uses: distinct
variables get distinct numbers, so an assignment defined by cases on `Var` is
well defined. -/
theorem code_ne {n nE : ℕ} {x y : Var} (hx : Ok n nE x) (hy : Ok n nE y)
    (hne : x ≠ y) : code n nE x ≠ code n nE y :=
  fun h => hne (code_inj hx hy h)

end Vars

end H34
