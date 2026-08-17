/-
Erdős problem #934 — the `d = 3` control, reduction side.

`H34.h_three_three : h 3 3 = 23` (Cambie–Cames van Batenburg–de Joannis de
Verclos–Kang) is one of the two published values this development would like to
reprove with its own machinery, and it is still a target in `H34/Targets.lean`.
What is proved here is the half that needs no encoder: the **case split**.

The four counting bounds of `H34/Reduction.lean` are parameterised in `d` — only
`t = 3` is baked in, and this control is at `t = 3` — so the `d = 4` argument of
`profile_mem_surviving'` runs verbatim at `d = 3` with different constants.  It
cuts the profile space to exactly **36** triples, against 123 at `d = 4`, and
those 36 are the cubes of the `d = 3` sweep.

CONTROL.  The 36 profiles proved exhaustive below agree **cube for cube** with
the 36 certificates of the `d = 3` sweep already run,
`cube_n1_4_n2_<n₂>_n3_<n₃>.lrat` (36/36 UNSAT).  Checked by filename against this list: identical, no
profile on either side without a match.  Note what that control is and is not —
those certificates refute formulas emitted by the *Python* encoder, so the
agreement is between this case split and the sweep's case list, not between
Lean's `encode` and the emitted CNFs.

What is NOT here, and what `h 3 3 = 23` still needs: the encoder.
`H34/Encode.lean` hardwires `d = 4` (the cap in `famDeg`, the floor in `famFmd`)
and `m = 71` (the floor in `famEdgeCount`); `H34/Complete.lean` carries them as
`MaxDegLE G 4` and `71 ≤ edgeCount G` hypotheses; `Canonical.exists_canonical`
carries both plus `survivingProfiles`.

MEASURED before deciding whether to generalise: the constants are
**parameters, not assumptions the proofs exploit**.

* `Cnf.atMost` and `Cnf.atLeastSeq` are generic in the bound `k`; their
  satisfaction lemmas ask only `1 ≤ k` and `countTrue ≤ k` / `k ≤ countTrue`.
* `Vars.Ok`'s `sDeg` bound `j < 5` is `d + 1` at `d = 4`, but it is an *upper*
  admissibility bound, so a `d = 3` counter (indices `j ≤ 3`) satisfies it
  unchanged.  **The numbering needs no edit at all for `d ≤ 4`**, and `code_inj`
  is untouched.
* Six of the nine families (`famBase`, `famParent`, `famMpDef`, `famMpMono`,
  `famPT`, `famPairs`) never mention `d` or `m`: they are about the layout and
  about `t = 3`, both shared.
* The three that do reduce to generic inequalities — `famDeg_complete` wants
  `ncard (N v) ≤ d`, `famEdgeCount_complete` wants `mfloor ≤ edgeCount`, and
  `famFmd_complete` wants `d ≤ ncard (N v₀)`, which comes from `Wlog`'s
  "`Δ ≤ d-1` caps the edge count below the floor" — `≤ 29 < 71` at `d = 4`, and
  `≤ 7 < 23` at `d = 3` (`Small.realised_le_seven`).

Probe: the three `(d, m) = (3, 23)` family definitions elaborate against the
existing numbering and counter machinery with **no change to either**, and
`encode` at the smallest `d = 3` profile is `8 705` clauses against `179 793` at
the smallest `d = 4` one.  So the generalisation is mechanical, and the sweep it
enables is 20× smaller.  Not started here: it edits `Complete.lean`, which is the
flagship theorem's foundation, and a half-finished pass there is worse than none.
-/
import H34.Reduction

namespace H34

open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {e : Sym2 V}

/-- The 36 layer profiles that admit `23` edges at `d = 3`.

The list is `{4} × {6,7,8} × [10 - n₂, 2n₂]`, which
`profile_mem_survivingThree'` proves exhaustive.  Compare `survivingProfiles`,
the 123 at `d = 4`: the profile space shrinks with `d`, as it must — the layer
bounds `|L₁| ≤ 2(d-1)` and `|L_{k+1}| ≤ (d-1)|L_k|` all tighten. -/
def survivingProfilesThree : List (ℕ × ℕ × ℕ) :=
  -- `n₂ = 6`: `4 ≤ n₃ ≤ 12` (9 profiles)
  [(4, 6, 4), (4, 6, 5), (4, 6, 6), (4, 6, 7), (4, 6, 8), (4, 6, 9), (4, 6, 10), (4, 6, 11),
  (4, 6, 12),
  -- `n₂ = 7`: `3 ≤ n₃ ≤ 14` (12 profiles)
  (4, 7, 3), (4, 7, 4), (4, 7, 5), (4, 7, 6), (4, 7, 7), (4, 7, 8), (4, 7, 9), (4, 7, 10), (4,
  7, 11), (4, 7, 12), (4, 7, 13), (4, 7, 14),
  -- `n₂ = 8`: `2 ≤ n₃ ≤ 16` (15 profiles)
  (4, 8, 2), (4, 8, 3), (4, 8, 4), (4, 8, 5), (4, 8, 6), (4, 8, 7), (4, 8, 8), (4, 8, 9), (4,
  8, 10), (4, 8, 11), (4, 8, 12), (4, 8, 13), (4, 8, 14), (4, 8, 15), (4, 8, 16)]

/-- The count, proved rather than asserted.  A mismatch here would mean a cube
without a certificate or a certificate without a cube, exactly as at `d = 4`. -/
theorem survivingProfilesThree_length : survivingProfilesThree.length = 36 := by decide

/-- The arithmetic half of the `d = 3` case split. -/
theorem mem_survivingProfilesThree_of {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = 4) (h₂lo : 6 ≤ n₂)
    (h₂hi : n₂ ≤ 8) (h₃lo : 10 ≤ n₂ + n₃) (h₃hi : n₃ ≤ 2 * n₂) :
    (n₁, n₂, n₃) ∈ survivingProfilesThree := by
  subst h₁
  interval_cases n₂
  · have hlo : 4 ≤ n₃ := by omega
    have hhi : n₃ ≤ 12 := by omega
    interval_cases n₃ <;> decide
  · have hlo : 3 ≤ n₃ := by omega
    have hhi : n₃ ≤ 14 := by omega
    interval_cases n₃ <;> decide
  · have hlo : 2 ≤ n₃ := by omega
    have hhi : n₃ ≤ 16 := by omega
    interval_cases n₃ <;> decide

/-- **The `d = 3` case split.**  A graph of maximum degree at most `3` with `23`
edges, all of whose edge pairs are at distance at most `2`, has one of the 36
profiles from every base edge.

This is `profile_mem_surviving'` with `d = 3`; the proof is the same four bounds.
`n₁ = 4` is forced rather than assumed: `n₁ ≤ 2(d-1) = 4` from above, and the
counting bound forces `n₂ ≥ 6` while `n₂ ≤ (d-1)n₁ = 2n₁`, so `n₁ ≥ 3`, and
`n₁ = 3` would need `n₂ ≥ 7 > 6 = 2n₁`. -/
theorem profile_mem_survivingThree' (hdeg : MaxDegLE G 3) (ht : Tight G 3)
    (he : e ∈ G.edgeSet) (hm : 23 ≤ edgeCount G) :
    layerProfile G e ∈ survivingProfilesThree := by
  have h1 : (layer G e 1).ncard ≤ 4 := by
    have := card_layer1' (d := 3) hdeg he
    omega
  have h2 : (layer G e 2).ncard ≤ 2 * (layer G e 1).ncard := by
    have h := card_layer_succ' (e := e) (d := 3) (k := 0) hdeg
    norm_num at h
    exact h
  have h3 : (layer G e 3).ncard ≤ 2 * (layer G e 2).ncard := by
    have h := card_layer_succ' (e := e) (d := 3) (k := 1) hdeg
    norm_num at h
    exact h
  have hA := two_mul_edgeCount_le hdeg ht he
  have hB := two_mul_edgeCount_le_card hdeg ht he
  exact mem_survivingProfilesThree_of (by omega) (by omega) (by omega) (by omega) h3

end H34
