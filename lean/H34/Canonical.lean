/-
Erdős problem #934 — the canonical layout, and the relabelling lemma.

WHY THIS FILE EXISTS, AND WHY IT COMES FIRST.  The encoder's symmetry breaking
is the one component where a bug makes the main theorem *false* rather than
unproved: an over-strong constraint silently deletes
legitimate configurations, every cube returns UNSAT, and the sweep reports
exactly what one hoped to see.  So the rule adopted here — "isolate it as a
standalone `canonicalise` lemma and prove that lemma *before* writing any
encoder, since if it cannot be proved nothing downstream is worth building" — is
what this file implements.

The layout being specified is the one `independent/layered.py` assumes:

  * vertices are `Fin (2 + n₁ + n₂ + n₃)`, and the BFS layers from the base edge
    are the *contiguous blocks* `{0,1}`, then `n₁`, then `n₂`, then `n₃`;
  * the base edge is `{0,1}`, and vertex `0` has maximum degree;
  * inside each block, the least-index parent in the previous block is
    non-decreasing.

`layered.py` also allows unused vertices to form a suffix of each block.  That
case does not arise here: the `d = 4` sweep pins `min_layer = (n₁,n₂,n₃)` equal
to the block sizes, so every vertex is used, and `CanonicalLayout` accordingly
requires every vertex to lie in its own block.  Anything weaker would be a
*different* encoding from the one the certificates refute.

STATUS: `exists_canonical` is proved.  The five steps of the strategy recorded at
the bottom of the file live in `H34/Support.lean` (step 1), here (steps 2, 3 and
5) and `H34/Relabel.lean` with `H34/Rank.lean` (step 4, the only one with real
content).
-/
import H34.Reduction
import H34.Odd
import H34.Relabel
import H34.Support

namespace H34

open scoped Classical

namespace Transport

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

/-- The equality form of `vertEdist_le_of_iso`, obtained by running the
inequality along `f` and again along `f.symm`.  `Canonical.exists_canonical`
needs equality, not `≤`: the layer of a vertex has to be *the same* after
relabelling, not merely no larger. -/
theorem vertEdist_of_iso (f : G ≃g G') (w a b : V) :
    vertEdist G' (f w) s(f a, f b) = vertEdist G w s(a, b) := by
  refine le_antisymm (vertEdist_le_of_iso f w a b) ?_
  have h := vertEdist_le_of_iso f.symm (f w) (f a) (f b)
  simpa using h

/-- Degrees are preserved, which is what carries `degZero` across the
relabelling.  This is `maxDegLE_of_iso`'s proof with the bound removed. -/
theorem ncard_neighborSet_of_iso (f : G ≃g G') (w : W) :
    (G'.neighborSet w).ncard = (G.neighborSet (f.symm w)).ncard := by
  have himg : G'.neighborSet w = f '' (G.neighborSet (f.symm w)) := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    constructor
    · intro hy
      refine ⟨f.symm y, ?_, by simp⟩
      simpa using (f.symm.map_adj_iff).mpr hy
    · rintro ⟨z, hz, rfl⟩
      have := (f.map_adj_iff).mpr hz
      simpa using this
  rw [himg, Set.ncard_image_of_injective _ f.injective]

end Transport

namespace Canonical

variable {n₁ n₂ n₃ : ℕ}

/-- Total vertex count of the layout. -/
abbrev size (n₁ n₂ n₃ : ℕ) : ℕ := 2 + n₁ + n₂ + n₃

/-- The two endpoints of the base edge, as vertices of the layout.  Named once
because `omega` will not see through the `size` abbreviation at each use site. -/
def v0 : Fin (size n₁ n₂ n₃) := ⟨0, by show 0 < 2 + n₁ + n₂ + n₃; omega⟩

/-- The other endpoint of the base edge. -/
def v1 : Fin (size n₁ n₂ n₃) := ⟨1, by show 1 < 2 + n₁ + n₂ + n₃; omega⟩

/-- The block index of a raw vertex number: `{0,1}` is block `0`, the next `n₁`
indices are block `1`, and so on.  This is the layout `layered.py` builds. -/
def blockIdx (n₁ n₂ : ℕ) (i : ℕ) : ℕ :=
  if i < 2 then 0 else if i < 2 + n₁ then 1 else if i < 2 + n₁ + n₂ then 2 else 3

/-- The parents of `v`: neighbours sitting one block lower. -/
def parents (G : SimpleGraph (Fin (size n₁ n₂ n₃))) (v : Fin (size n₁ n₂ n₃)) :
    Set (Fin (size n₁ n₂ n₃)) :=
  {p | G.Adj p v ∧ blockIdx n₁ n₂ p.1 + 1 = blockIdx n₁ n₂ v.1}

/-- The least-index parent, as a raw natural number; `size n₁ n₂ n₃` (an index
no vertex has) when there is none, so that a parentless vertex compares above
every real parent rather than below it. -/
noncomputable def minParent (G : SimpleGraph (Fin (size n₁ n₂ n₃)))
    (v : Fin (size n₁ n₂ n₃)) : ℕ :=
  sInf (insert (size n₁ n₂ n₃) {i | ∃ p ∈ parents (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) G v, p.1 = i})

/-- The canonical layout assumed by the encoder.  Every field is a constraint
the CNF imposes, so a valid graph failing any of them would be excluded by the
encoding — which is exactly the failure mode `exists_canonical` rules out. -/
structure CanonicalLayout (G : SimpleGraph (Fin (size n₁ n₂ n₃))) : Prop where
  /-- the base edge is `{0,1}` -/
  base : G.Adj v0 v1
  /-- the contiguous blocks really are the BFS layers from the base edge: each
  vertex sits in the layer its index dictates -/
  blocks : ∀ v : Fin (size n₁ n₂ n₃),
    v ∈ layer G s(v0, v1) (blockIdx n₁ n₂ v.1)
  /-- vertex `0` has maximum degree (the encoder's `force_max_deg`) -/
  degZero : ∀ v : Fin (size n₁ n₂ n₃),
    (G.neighborSet v).ncard ≤ (G.neighborSet v0).ncard
  /-- least-index parent is non-decreasing along each block.  Stated for
  consecutive indices, which is how `layered.py` emits it; monotonicity across a
  whole block follows by transitivity. -/
  minParentMono : ∀ v w : Fin (size n₁ n₂ n₃),
    v.1 + 1 = w.1 → blockIdx n₁ n₂ v.1 = blockIdx n₁ n₂ w.1 →
    minParent G v ≤ minParent G w

/-! ### Step 4, packaged

`H34/Relabel.lean` produces the numbering; this turns it into a graph on
`Fin (size n₁ n₂ n₃)` and checks the four fields of `CanonicalLayout` against it.
The only field with content is `minParentMono`, and it is proved by showing that
`minParent` of the relabelled graph *is* `Relabel.kappa` — same `sInf`, same junk
value — after which `Relabel.kappa_le_of_idx_le` is the whole argument. -/

/-- The relabelling, as a graph in canonical layout isomorphic to the original.
`h1` and `h2` say the first two block sizes are the first two layer sizes; `hn`
says the blocks exhaust the vertices; `hmax` is step 2's choice of `v₀`. -/
theorem exists_layout {W : Type} [Fintype W] (D : Relabel.Data W)
    (hn : Fintype.card W = size n₁ n₂ n₃)
    (h1 : (Relabel.Lay D 1).card = n₁) (h2 : (Relabel.Lay D 2).card = n₂)
    (hmax : ∀ v : W, (D.H.neighborSet v).ncard ≤ (D.H.neighborSet D.v₀).ncard) :
    ∃ (G' : SimpleGraph (Fin (size n₁ n₂ n₃))) (_f : D.H ≃g G'), CanonicalLayout G' := by
  classical
  -- the relabelling, moved across `Fintype.card W = size n₁ n₂ n₃`
  let ψ : W ≃ Fin (size n₁ n₂ n₃) := (Relabel.equivFin D).trans (finCongr hn)
  have hψ : ∀ v : W, ((ψ v : Fin (size n₁ n₂ n₃)) : ℕ) = Relabel.idx D v := by
    intro v; simp [ψ]
  refine ⟨D.H.map ψ.toEmbedding, SimpleGraph.Iso.map ψ D.H, ?_⟩
  set G' : SimpleGraph (Fin (size n₁ n₂ n₃)) := D.H.map ψ.toEmbedding with hG'
  set f : D.H ≃g G' := SimpleGraph.Iso.map ψ D.H with hf
  have hadj : ∀ a b : W, G'.Adj (ψ a) (ψ b) ↔ D.H.Adj a b := fun a b => f.map_adj_iff
  have hsurj : ∀ v' : Fin (size n₁ n₂ n₃), ∃ v : W, ψ v = v' :=
    fun v' => ⟨ψ.symm v', ψ.apply_symm_apply v'⟩
  -- where each block starts
  have hoff1 : Relabel.off D 1 = 2 := Relabel.off_one
  have hoff2 : Relabel.off D 2 = 2 + n₁ := by rw [Relabel.off_succ, hoff1, h1]
  have hoff3 : Relabel.off D 3 = 2 + n₁ + n₂ := by rw [Relabel.off_succ, hoff2, h2]
  have hoff4 : Relabel.off D 4 = size n₁ n₂ n₃ := by rw [Relabel.off_four, hn]
  have hoff0 : Relabel.off D 0 = 0 := Relabel.off_zero
  -- the blocks are the layers
  have hblock : ∀ v : W, blockIdx n₁ n₂ (Relabel.idx D v) = Relabel.lay D v := by
    intro v
    have hlo := Relabel.off_le_idx (D := D) v
    have hhi := Relabel.idx_lt_off_succ (D := D) v
    have h4 := Relabel.lay_lt_four (D := D) v
    obtain ⟨k, hk⟩ : ∃ k, Relabel.lay D v = k := ⟨_, rfl⟩
    rw [hk] at hlo hhi h4 ⊢
    interval_cases k <;> norm_num at hlo hhi <;>
      unfold blockIdx <;> split_ifs <;> omega
  have hblockψ : ∀ v : W, blockIdx n₁ n₂ ((ψ v : Fin (size n₁ n₂ n₃)) : ℕ) = Relabel.lay D v := by
    intro v; rw [hψ, hblock]
  -- the two endpoints of the base edge get indices `0` and `1`
  have hv0 : (v0 : Fin (size n₁ n₂ n₃)) = ψ D.v₀ :=
    Fin.ext (by rw [hψ, Relabel.idx_v₀]; rfl)
  have hv1 : (v1 : Fin (size n₁ n₂ n₃)) = ψ D.u₀ :=
    Fin.ext (by rw [hψ, Relabel.idx_u₀]; rfl)
  -- `blocks`
  have hblocks : ∀ v' : Fin (size n₁ n₂ n₃),
      v' ∈ layer G' s(v0, v1) (blockIdx n₁ n₂ (v' : ℕ)) := by
    intro v'
    obtain ⟨v, rfl⟩ := hsurj v'
    rw [mem_layer_iff, hblockψ, hv0, hv1]
    calc vertEdist G' (ψ v) s(ψ D.v₀, ψ D.u₀)
        = vertEdist D.H v s(D.v₀, D.u₀) := Transport.vertEdist_of_iso f v D.v₀ D.u₀
      _ = ((Relabel.lay D v : ℕ) : ℕ∞) := mem_layer_iff.mp (Relabel.lay_mem v)
  -- `degZero`
  have hdeg : ∀ v' : Fin (size n₁ n₂ n₃),
      (G'.neighborSet v').ncard ≤ (G'.neighborSet v0).ncard := by
    intro v'
    rw [hv0, Transport.ncard_neighborSet_of_iso f v',
      Transport.ncard_neighborSet_of_iso f (ψ D.v₀)]
    have hfix : f.symm (ψ D.v₀) = D.v₀ := f.symm_apply_apply D.v₀
    rw [hfix]
    exact hmax _
  -- `minParent` of the relabelled graph is `Relabel.kappa`
  have hparents : ∀ (v : W) (k : ℕ), Relabel.lay D v = k + 1 →
      {i | ∃ p ∈ parents G' (ψ v), (p : ℕ) = i}
        = {i | ∃ p ∈ Relabel.Lay D k, D.H.Adj p v ∧ Relabel.idxAt D k p = i} := by
    intro v k hk
    ext i
    simp only [Set.mem_setOf_eq, parents]
    constructor
    · rintro ⟨p, ⟨hpadj, hpb⟩, rfl⟩
      obtain ⟨q, rfl⟩ := hsurj p
      rw [hblockψ, hblockψ, hk] at hpb
      have hqmem : q ∈ Relabel.Lay D k := Relabel.mem_Lay.mpr (by omega)
      exact ⟨q, hqmem, (hadj q v).mp hpadj, by rw [Relabel.idxAt_eq_idx hqmem, hψ]⟩
    · rintro ⟨q, hq, hqadj, rfl⟩
      refine ⟨ψ q, ⟨(hadj q v).mpr hqadj, ?_⟩, ?_⟩
      · rw [hblockψ, hblockψ, hk, Relabel.mem_Lay.mp hq]
      · rw [hψ, Relabel.idxAt_eq_idx hq]
  have hmp : ∀ (v : W) (k : ℕ), Relabel.lay D v = k + 1 →
      minParent G' (ψ v) = Relabel.kappa D (Relabel.lay D v) v := by
    intro v k hk
    unfold minParent
    rw [hparents v k hk, hk, Relabel.kappa_succ, hn]
  have hmp0 : ∀ v : W, Relabel.lay D v = 0 →
      minParent G' (ψ v) = size n₁ n₂ n₃ := by
    intro v hv
    unfold minParent
    have hempty : {i | ∃ p ∈ parents G' (ψ v), (p : ℕ) = i} = ∅ := by
      ext i
      simp only [Set.mem_setOf_eq, parents, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, ⟨-, hpb⟩, -⟩
      rw [hblockψ, hv] at hpb
      omega
    rw [hempty]
    simp
  -- `minParentMono`
  have hmono : ∀ v' w' : Fin (size n₁ n₂ n₃), (v' : ℕ) + 1 = (w' : ℕ) →
      blockIdx n₁ n₂ (v' : ℕ) = blockIdx n₁ n₂ (w' : ℕ) →
      minParent G' v' ≤ minParent G' w' := by
    intro v' w' hsucc hbl
    obtain ⟨v, rfl⟩ := hsurj v'
    obtain ⟨w, rfl⟩ := hsurj w'
    rw [hblockψ, hblockψ] at hbl
    rw [hψ, hψ] at hsucc
    rcases Nat.eq_zero_or_pos (Relabel.lay D v) with h0 | hpos
    · rw [hmp0 v h0, hmp0 w (by omega)]
    · obtain ⟨k, hk⟩ : ∃ k, Relabel.lay D v = k + 1 :=
        ⟨Relabel.lay D v - 1, by omega⟩
      rw [hmp v k hk, hmp w k (hbl ▸ hk), ← hbl]
      exact Relabel.kappa_le_of_idx_le hbl (by omega)
  exact
    { base := by rw [hv0, hv1]; exact (hadj D.v₀ D.u₀).mpr D.hadj
      blocks := hblocks
      degZero := hdeg
      minParentMono := fun v w h₁ h₂ => hmono v w h₁ h₂ }

/-- **The canonicalisation lemma.**  Every valid graph with at least `71` edges
can be relabelled into the encoder's canonical layout, at one of the `123`
surviving profiles, without changing its edge count.

This is the statement whose failure would make the whole search vacuous, and it
is the one to settle before any encoder is written.
-/
theorem exists_canonicalP {d mfloor : ℕ} (hm1 : 1 ≤ mfloor) {profiles : List (ℕ × ℕ × ℕ)}
    (hprof : ∀ (W : Type) (_ : Finite W) (H : SimpleGraph W) (f : Sym2 W),
      MaxDegLE H d → Tight H 3 → f ∈ H.edgeSet → mfloor ≤ edgeCount H →
      ((layer H f 1).ncard, (layer H f 2).ncard, (layer H f 3).ncard) ∈ profiles)
    {V : Type} [Finite V] (G : SimpleGraph V)
    (hd : MaxDegLE G d) (ht : Tight G 3) (hm : mfloor ≤ edgeCount G) :
    ∃ (n₁ n₂ n₃ : ℕ) (G' : SimpleGraph (Fin (size n₁ n₂ n₃))),
      (n₁, n₂, n₃) ∈ profiles ∧
      CanonicalLayout G' ∧ MaxDegLE G' d ∧ Tight G' 3 ∧ edgeCount G' = edgeCount G := by
  classical
  haveI : Fintype ↥G.support := Fintype.ofFinite _
  -- Step 1: pass to the support, which changes nothing and kills the isolated vertices
  have hSC : Support.EdgeClosed G G.support := Support.support_edgeClosed
  have hHd : MaxDegLE (G.induce G.support) d := Support.maxDegLE_induce hd
  have hHt : Tight (G.induce G.support) 3 := Support.tight_induce hSC ht
  have hHe : edgeCount (G.induce G.support) = edgeCount G := Support.edgeCount_induce hSC
  have hHm : mfloor ≤ edgeCount (G.induce G.support) := by omega
  -- Step 2: a base edge at a vertex of maximum degree
  obtain ⟨a, b, hab⟩ : ∃ a b : V, G.Adj a b := by
    by_contra hE
    push_neg at hE
    have hempty : G.edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x y => simp [hE x y]
    rw [edgeCount, hempty, Set.ncard_empty] at hm
    omega
  haveI : Nonempty ↥G.support := ⟨⟨a, ⟨b, hab⟩⟩⟩
  obtain ⟨v₀, hv₀⟩ :=
    Finite.exists_max (fun v : ↥G.support => ((G.induce G.support).neighborSet v).ncard)
  obtain ⟨u₀, hu₀⟩ := Support.support_noIsolated (G := G) v₀
  let D : Relabel.Data ↥G.support :=
    { H := G.induce G.support, v₀ := v₀, u₀ := u₀, hadj := hu₀, htight := hHt,
      hnoiso := fun v => Support.support_noIsolated v }
  -- Step 3: read off the profile
  have hprofile : ((layer D.H D.e₀ 1).ncard, (layer D.H D.e₀ 2).ncard,
      (layer D.H D.e₀ 3).ncard) ∈ profiles :=
    hprof _ inferInstance D.H D.e₀ hHd hHt D.mem_edgeSet hHm
  have hL1 : (Relabel.Lay D 1).card = (layer D.H D.e₀ 1).ncard :=
    (Relabel.layer_ncard (D := D) (k := 1) (by norm_num)).symm
  have hL2 : (Relabel.Lay D 2).card = (layer D.H D.e₀ 2).ncard :=
    (Relabel.layer_ncard (D := D) (k := 2) (by norm_num)).symm
  have hL3 : (Relabel.Lay D 3).card = (layer D.H D.e₀ 3).ncard :=
    (Relabel.layer_ncard (D := D) (k := 3) (by norm_num)).symm
  -- the four blocks exhaust the vertices, which is what step 1 bought
  have hcard : Fintype.card ↥G.support
      = size (layer D.H D.e₀ 1).ncard (layer D.H D.e₀ 2).ncard (layer D.H D.e₀ 3).ncard := by
    have hsum := Relabel.card_eq_sum_lay (D := D)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Relabel.card_Lay_zero, hL1, hL2, hL3] at hsum
    rw [hsum]
  -- Steps 4 and 5
  obtain ⟨G', f, hlayout⟩ := exists_layout D hcard hL1 hL2 (fun v => hv₀ v)
  exact ⟨_, _, _, G', hprofile, hlayout, Transport.maxDegLE_of_iso f hHd,
    Transport.tight_of_iso f hHt, by rw [Transport.edgeCount_of_iso f]; exact hHe⟩


/-- **The canonicalisation lemma.**  Every valid graph with at least `71` edges
can be relabelled into the encoder's canonical layout, at one of the `123`
surviving profiles, without changing its edge count.

This is the statement whose failure would make the whole search vacuous, and it
is the one to settle before any encoder is written.
Statement unchanged; it is now the `(d, mfloor) = (4, 71)` instance of
`exists_canonicalP`. -/
theorem exists_canonical {V : Type} [Finite V] (G : SimpleGraph V)
    (hd : MaxDegLE G 4) (ht : Tight G 3) (hm : 71 ≤ edgeCount G) :
    ∃ (n₁ n₂ n₃ : ℕ) (G' : SimpleGraph (Fin (size n₁ n₂ n₃))),
      (n₁, n₂, n₃) ∈ survivingProfiles ∧
      CanonicalLayout G' ∧ MaxDegLE G' 4 ∧ Tight G' 3 ∧ edgeCount G' = edgeCount G :=
  exists_canonicalP (by norm_num)
    (fun _ _ _ _ hd' ht' he' hm' => profile_mem_surviving' hd' ht' he' hm') G hd ht hm

/-! ### How the proof is put together

The five steps, and where each of them lives now that they are proved.

1. **Discard isolated vertices** — `H34/Support.lean`.  `edgeCount`, `MaxDegLE`
   and `Tight` are unchanged by passing to `G.induce G.support`; the one step
   Mathlib does not supply is that a walk between two vertices of an edge-closed
   set never leaves it, so `edist` is unchanged too.  The point of the step is
   arithmetic rather than graph-theoretic: an isolated vertex is at `vertEdist`
   `⊤` from the base edge, hence in *no* layer, so the block sizes would not add
   up to the vertex count while any survived.

2. **Choose the base edge** — `Finite.exists_max` gives a vertex `v₀` of maximum
   degree, and step 1 guarantees it has a neighbour.  `degZero` is then the
   maximality, transported.  Note that the encoder's own justification for
   `force_max_deg` needs only "`Δ ≤ 3` cannot reach 71 edges", which
   `two_mul_edgeCount_le` gives at `d = 3` (`m ≤ 29`) — no dependence on the
   unproved `h₃(3) = 23` control.

3. **Read off the profile** — `profile_mem_surviving'`, already proved, applied
   to `D.e₀`.

4. **Build the relabelling** — `H34/Relabel.lean` on top of `H34/Rank.lean`, and
   the only step with real content.  Vertices are ordered by layer, then within
   each layer by least-index parent *in the already-fixed previous layer*; that
   is a recursion on the layer index, since layer `k`'s order is defined from
   indices already assigned to layer `k-1`.  `Relabel.kappa` is the recursion,
   `Relabel.idx` reads it off, and `Relabel.equivFin` packages the result as a
   bijection.

5. **Transport** — `Transport.tight_of_iso`, `maxDegLE_of_iso` and
   `edgeCount_of_iso` from `H34/Odd.lean`, plus `vertEdist_of_iso` and
   `ncard_neighborSet_of_iso` added above, carry the properties across.

The risk flagged when this was a plan — that `minParent`'s junk value for a
parentless vertex might disturb the sort — is retired by construction rather
than by argument: `Relabel.kappa` uses *the same* `sInf (insert (card W) …)`
shape, so `exists_layout` proves `minParent G' (ψ v) = Relabel.kappa D (lay v) v`
as an identity of `sInf`s over equal sets, and monotonicity of the sort is then
the whole of `minParentMono`. -/

end Canonical

end H34
