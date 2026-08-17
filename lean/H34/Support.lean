/-
Erdős problem #934 — deleting isolated vertices.

Step 1 of `exists_canonical` (H34/Canonical.lean).  `CanonicalLayout` puts every
vertex of `Fin (2 + n₁ + n₂ + n₃)` into one of the four blocks, so the vertex
count has to be *exactly* the sum of the four layer sizes.  An isolated vertex is
in no layer at all (`vertEdist` to the base edge is `⊤`, not a natural number),
and a tight graph may perfectly well have one — adding an isolated vertex to `O₄`
adds no edges and so cannot break tightness.  They therefore have to go, and this
file is the proof that removing them changes nothing that matters.

The one step Mathlib does not supply is `exists_walk_induce`: a walk of `G`
between two vertices of an edge-closed set `S` never leaves `S`, because every
vertex it passes through is an endpoint of one of its edges.  Everything else —
`Tight`, `MaxDegLE`, `edgeCount` — follows from that plus the embedding
`G.induce S ↪g G`.

Stated for an arbitrary *edge-closed* set rather than for `G.support` itself, so
that the induction has nothing to do with isolation; `support_edgeClosed` is the
one-line instance that is actually used.
-/
import H34.Reduction

namespace H34

namespace Support

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {d : ℕ}

/-- `S` contains every endpoint of every edge of `G`.  For `S = G.support` this
holds by definition, and it is the only property the deletion argument uses. -/
def EdgeClosed (G : SimpleGraph V) (S : Set V) : Prop := ∀ ⦃a b : V⦄, G.Adj a b → a ∈ S

theorem support_edgeClosed : EdgeClosed G G.support := fun _ b hab => ⟨b, hab⟩

theorem mem_of_adj_right (hS : EdgeClosed G S) {a b : V} (hab : G.Adj a b) : b ∈ S :=
  hS hab.symm

/-- Adjacency in the induced graph is adjacency of the underlying vertices. -/
theorem induce_adj {a b : S} : (G.induce S).Adj a b ↔ G.Adj ↑a ↑b := Iff.rfl

/-- **The step Mathlib does not have.**  A walk between two vertices of an
edge-closed set stays inside the set, so it is a walk of the induced graph, of
the same length. -/
theorem exists_walk_induce (hS : EdgeClosed G S) {x y : V} (p : G.Walk x y) :
    ∀ (hx : x ∈ S) (hy : y ∈ S),
      ∃ q : (G.induce S).Walk ⟨x, hx⟩ ⟨y, hy⟩, q.length = p.length := by
  induction p with
  | nil => exact fun _ _ => ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons h p ih =>
    intro hx hy
    obtain ⟨q, hq⟩ := ih (mem_of_adj_right hS h) hy
    have hadj : (G.induce S).Adj ⟨_, hx⟩ ⟨_, mem_of_adj_right hS h⟩ := h
    exact ⟨SimpleGraph.Walk.cons hadj q, by simpa using hq⟩

theorem edist_induce_le (hS : EdgeClosed G S) (u v : S) :
    (G.induce S).edist u v ≤ G.edist ↑u ↑v := by
  by_cases h : G.edist (↑u : V) ↑v = ⊤
  · rw [h]; exact le_top
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top h
    obtain ⟨q, hq⟩ := exists_walk_induce hS p u.2 v.2
    calc (G.induce S).edist u v ≤ (q.length : ℕ∞) := SimpleGraph.edist_le q
      _ = (p.length : ℕ∞) := by rw [hq]
      _ = G.edist ↑u ↑v := hp

theorem vertEdist_induce_le (hS : EdgeClosed G S) (w a b : S) :
    vertEdist (G.induce S) w s(a, b) ≤ vertEdist G ↑w s(↑a, ↑b) := by
  rw [vertEdist_mk, vertEdist_mk]
  exact min_le_min (edist_induce_le hS w a) (edist_induce_le hS w b)

theorem edgeEdist_induce_le (hS : EdgeClosed G S) (a b c e : S) :
    edgeEdist (G.induce S) s(a, b) s(c, e) ≤ edgeEdist G s(↑a, ↑b) s(↑c, ↑e) := by
  rw [edgeEdist_eq_min_four, edgeEdist_eq_min_four]
  exact min_le_min (min_le_min (edist_induce_le hS a c) (edist_induce_le hS a e))
    (min_le_min (edist_induce_le hS b c) (edist_induce_le hS b e))

theorem tight_induce (hS : EdgeClosed G S) {t : ℕ} (ht : Tight G t) : Tight (G.induce S) t := by
  intro e' he' f' hf'
  induction e' using Sym2.ind with
  | _ a b =>
  induction f' using Sym2.ind with
  | _ c e =>
  exact lt_of_le_of_lt (edgeEdist_induce_le hS a b c e) (ht _ he' _ hf')

theorem maxDegLE_induce [Finite V] (hd : MaxDegLE G d) : MaxDegLE (G.induce S) d := by
  intro u
  have himg : Subtype.val '' ((G.induce S).neighborSet u) ⊆ G.neighborSet ↑u := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  calc ((G.induce S).neighborSet u).ncard
      = (Subtype.val '' ((G.induce S).neighborSet u)).ncard :=
        (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (G.neighborSet ↑u).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
    _ ≤ d := hd _

theorem edgeSet_induce (hS : EdgeClosed G S) :
    G.edgeSet = (Sym2.map Subtype.val) '' (G.induce S).edgeSet := by
  ext f
  induction f using Sym2.ind with
  | _ x y =>
  simp only [SimpleGraph.mem_edgeSet, Set.mem_image]
  constructor
  · intro hxy
    exact ⟨s(⟨x, hS hxy⟩, ⟨y, mem_of_adj_right hS hxy⟩), hxy, by simp⟩
  · rintro ⟨g, hg, hgeq⟩
    induction g using Sym2.ind with
    | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at hg
    have hadj : G.Adj ↑a ↑b := hg
    have heq2 : s((↑a : V), (↑b : V)) = s(x, y) := by simpa using hgeq
    rcases Sym2.eq_iff.mp heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm

theorem edgeCount_induce (hS : EdgeClosed G S) : edgeCount (G.induce S) = edgeCount G := by
  rw [edgeCount, edgeCount, edgeSet_induce hS,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- After the deletion no vertex is isolated — which is what step 1 is for. -/
theorem support_noIsolated (u : G.support) :
    ∃ w : G.support, (G.induce G.support).Adj u w := by
  obtain ⟨z, hz⟩ := u.2
  exact ⟨⟨z, ⟨↑u, hz.symm⟩⟩, hz⟩

end Support

end H34
