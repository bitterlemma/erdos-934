/-
Erdős problem #934 — definitions.

The quantity: `h t d` is the least `m` such that every graph with `m` edges and
maximum degree at most `d` contains two edges at distance at least `t`, where the
distance between two edges is the minimum graph distance between an endpoint of
one and an endpoint of the other.

Everything here is a *definition*; no proofs live in this file.  The design
constraints that shaped it are recorded as comments, because two of them are the
places where a plausible-looking formalisation would silently state a different
theorem from the one we mean.
-/
import Mathlib

namespace H34

open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-!
### Distance between edges

FOOTGUN, deliberately avoided.  `SimpleGraph.dist : V → V → ℕ` returns `0` when
its arguments are *unreachable*, because it is an `sInf` over an empty set.  A
definition of edge distance built on `dist` would therefore rate two edges in
different components as being at distance `0`, i.e. as close as possible.  Every
disconnected union of copies of the extremal graph would then count as tight, the
maximum edge count would be unbounded, and the upper-bound half of the main
theorem would be *false* under that definition while still looking correct.

We use `SimpleGraph.edist : V → V → ℕ∞` instead, which is `⊤` exactly on
unreachable pairs (`SimpleGraph.edist_ne_top_iff_reachable`).
-/

/-- Distance from a vertex to an edge: `⨅ v ∈ e, edist w v`, valued in `ℕ∞`. -/
noncomputable def vertEdist (G : SimpleGraph V) (w : V) (e : Sym2 V) : ℕ∞ :=
  ⨅ v ∈ e, G.edist w v

/-- Distance between two edges: `min` over endpoints of each, valued in `ℕ∞`.
Adjacent edges are at distance `0`; edges joined by a single edge are at
distance `1`.  This is the min-endpoint convention, pinned by three published
values (see §2.1 of the paper). -/
noncomputable def edgeEdist (G : SimpleGraph V) (e f : Sym2 V) : ℕ∞ :=
  ⨅ u ∈ e, vertEdist G u f

/-- `G` is `t`-tight when every two of its edges are at distance `< t`, i.e. at
distance at most `t - 1`.  Stated with `<` against a coerced `t : ℕ∞` so that
the unreachable case (`edgeEdist = ⊤`) is correctly excluded. -/
def Tight (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, edgeEdist G e f < (t : ℕ∞)

/-- Maximum degree at most `d`, stated with `Set.ncard` so that no
`DecidableRel G.Adj` or `Fintype` instance has to be threaded through. -/
def MaxDegLE (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v : V, (G.neighborSet v).ncard ≤ d

/-- Number of edges, as a total function via `Set.ncard`. -/
noncomputable def edgeCount (G : SimpleGraph V) : ℕ := G.edgeSet.ncard

/-!
### The extremal quantity

MODELLING CHOICE.  `Realised` quantifies over graphs on `Fin n`.  The
mathematical statement quantifies over all finite graphs; the two agree, but the
bridge is a transport-along-an-equivalence lemma (`realised_of_finite` below,
currently a plan item, not a theorem).  Upper-bound statements are given for an
arbitrary `Finite` vertex type so that they do not depend on that bridge.
-/

/-- `Realised d t m` : some `t`-tight graph of maximum degree at most `d` has
exactly `m` edges. -/
def Realised (d t m : ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), MaxDegLE G d ∧ Tight G t ∧ edgeCount G = m

/-- The largest number of edges in a `t`-tight graph of maximum degree at most
`d`.  As an `sSup` over `Set ℕ` this is junk (`0`) unless the set is nonempty and
bounded above; boundedness is exactly the content of the counting bound. -/
noncomputable def maxEdges (d t : ℕ) : ℕ := sSup {m | Realised d t m}

/-- The Erdős-problem quantity, in the *threshold* reading:
`h t d = maxEdges d t + 1`.

The literal reading of the problem statement — least `m` such that *no* graph
with exactly `m` edges is tight — is a different function, `hLiteral` below.
They are not equal in general, because tightness is not preserved by edge
deletion.  §2.2 of the paper shows the literature uses the threshold reading:
the literal one contradicts the published `h 2 4 = 21`. -/
noncomputable def h (t d : ℕ) : ℕ := maxEdges d t + 1

/-- The literal reading, recorded so that the distinction can be stated rather
than assumed. -/
noncomputable def hLiteral (t d : ℕ) : ℕ := sInf {m | ¬ Realised d t m}

/-!
### Layers

The finite-reduction lemma partitions the vertices of a tight graph by their
distance to a fixed edge.  For `t = 3` only the layers `0,1,2,3` are inhabited.
-/

/-- `layer G e k` : the vertices at distance exactly `k` from the edge `e`. -/
def layer (G : SimpleGraph V) (e : Sym2 V) (k : ℕ) : Set V :=
  {w | vertEdist G w e = (k : ℕ∞)}

/-- The layer profile `(|L₁|, |L₂|, |L₃|)` from a fixed edge — the object the
computation's case split ranges over. -/
noncomputable def layerProfile (G : SimpleGraph V) (e : Sym2 V) : ℕ × ℕ × ℕ :=
  ((layer G e 1).ncard, (layer G e 2).ncard, (layer G e 3).ncard)

/-- The odd graph `O₄ = KG(7,3)`: vertices are the 3-element subsets of `Fin 7`,
adjacent when disjoint.  Kumar–Mohar–Pragada's witness for `h 3 4 ≥ 71`. -/
def OddGraph4 : SimpleGraph {s : Finset (Fin 7) // s.card = 3} where
  Adj a b := Disjoint a.1 b.1
  symm := ⟨fun _ _ hab => hab.symm⟩
  loopless := ⟨fun a hd => by
    have h0 : a.1 = ∅ := (Finset.disjoint_self_iff_empty _).mp hd
    have h3 : a.1.card = 3 := a.2
    rw [h0, Finset.card_empty] at h3
    exact absurd h3 (by decide)⟩

end H34
