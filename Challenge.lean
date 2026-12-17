module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Written on the Wall II (WOWII) Conjecture #157

Exact statement matching `WrittenOnTheWallII.GraphConjecture157.conjecture157`
in `google-deepmind/formal-conjectures`:

> For a simple connected finite graph $G$,
> $$L_s(G) \ge f_1(G) + \sqrt{2 \max \{ |E(R(v))| : v \text{ a center of } G \}},$$
> where $L_s(G)$ is the maximum number of leaves of a spanning tree, $f_1(G)$ is the number of
> vertices of degree one, $R(v)$ is the set of vertices at distance $\operatorname{rad}(G)$ from
> $v$, and $E(R(v))$ is the set of edges with both ends in $R(v)$.
-/

@[expose] public section

namespace WOWII157

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Maximum number of leaves over all spanning trees of `G` (`0` if `G` is not connected). -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- The set of pendant vertices (vertices of degree 1) of `G`. -/
noncomputable def pendantVertices (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter (fun v => G.degree v = 1)

/-- Edges of `G` whose two endpoints lie in `S`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

namespace Palomar

/-- **WOWII Conjecture #157**: for every nonempty finite connected simple graph `G`,
`f_1(G) + √(2 * max_{v center} |E(R(v))|) ≤ Ls G`. -/
theorem conjecture157 [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let R (v : α) := Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
    let maxE := (Finset.univ.filter fun v => G.eccent v = G.radius).sup
      fun v => (internalEdges G (R v)).card
    ((pendantVertices G).card : ℝ) + Real.sqrt (2 * maxE) ≤ Ls G := by
  sorry

end Palomar

end WOWII157
