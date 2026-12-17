module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Written on the Wall II (WOWII) Conjecture #190

This file states the exact target theorem of Written on the Wall II (WOWII)
Conjecture #190 from the Graffiti.pc collection (maintained by E. DeLaVina),
matching `WrittenOnTheWallII.GraphConjecture190.conjecture190` in
`google-deepmind/formal-conjectures`:

> Let $G$ be a simple connected finite graph. If
> $$\frac{L_s(G) + 1}{2} \le \sigma(G),$$
> then $G$ is traceable (contains a Hamiltonian path), where $L_s(G)$ is the
> maximum number of leaves over all spanning trees of $G$ and $\sigma(G)$ is
> the second smallest degree of $G$ (defaulting to $0$ for $|V(G)| \le 1$).
-/

@[expose] public section

namespace WOWII190

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum number of leaves over all spanning trees of `G`. -/
noncomputable def Ls (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- Nondecreasing degree sequence of `G`. -/
noncomputable def degreeSequence (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : V => G.degree v).sort (· ≤ ·)

/-- Second smallest vertex degree `σ(G)` (`0` if `|V| ≤ 1`). -/
noncomputable def secondSmallestDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0

/-- `G` is traceable if it contains a Hamiltonian walk. -/
def IsTraceable (G : SimpleGraph V) : Prop :=
  ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

namespace Palomar

/-- **WOWII Conjecture #190 (all connected finite simple graphs, including `|V| = 1`)**:
if `(Ls G + 1) / 2 ≤ secondSmallestDegree G`, then `IsTraceable G`. -/
theorem wowii_190_all_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  sorry

/-- **WOWII Conjecture #190 (`[Nontrivial V]`, matching `formal-conjectures` verbatim)**:
for any connected finite simple graph on `n > 1` vertices,
`(Ls G + 1) / 2 ≤ secondSmallestDegree G` implies `IsTraceable G`. -/
theorem conjecture190_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  sorry

end Palomar

end WOWII190
