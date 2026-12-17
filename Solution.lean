module

public import WOWII157

/-! Solution entry point for Palomar Comparator (WOWII #157). -/

@[expose] public section

namespace WOWII157.Palomar

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem conjecture157 [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let R (v : α) := Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
    let maxE := (Finset.univ.filter fun v => G.eccent v = G.radius).sup
      fun v => (internalEdges G (R v)).card
    ((pendantVertices G).card : ℝ) + Real.sqrt (2 * maxE) ≤ Ls G :=
  WOWII157.conjecture157 G h

end WOWII157.Palomar
