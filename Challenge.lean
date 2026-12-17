module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Written on the Wall II (WOWII) Conjecture #169

Exact statement matching `WrittenOnTheWallII.GraphConjecture169.conjecture169`
in `google-deepmind/formal-conjectures`:

> For a simple connected finite graph $G$ on at least two vertices,
> $$L_s(G) \ge 1 + \max_v \operatorname{dist}_{\mathrm{even}}(v) - \min_v \operatorname{dist}_{\mathrm{even}}(v),$$
> where $L_s(G)$ is the maximum number of leaves of a spanning tree and
> $\operatorname{dist}_{\mathrm{even}}(v)$ is the number of vertices at even distance from $v$
> (including $v$ itself, since $\operatorname{dist}(v, v) = 0$ is even).
-/

@[expose] public section

namespace WOWII169

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Maximum number of leaves over all spanning trees of `G` (`0` if `G` is not connected). -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- `distEven G v` counts the vertices at even distance from `v` in `G` (including `v`). -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter fun w => Even (G.dist v w)).card

namespace Palomar

/-- **WOWII Conjecture #169**: for every nontrivial finite connected simple graph `G`,
`1 + max_v distEven(v) - min_v distEven(v) ≤ Ls G`. -/
theorem conjecture169 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
    1 + (maxDistEven : ℝ) - minDistEven ≤ Ls G := by
  sorry

end Palomar

end WOWII169
