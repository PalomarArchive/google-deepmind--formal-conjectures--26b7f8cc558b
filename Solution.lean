module

public import WOWII169

/-! Solution entry point for Palomar Comparator (WOWII #169). -/

@[expose] public section

namespace WOWII169.Palomar

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem conjecture169 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
    1 + (maxDistEven : ℝ) - minDistEven ≤ Ls G :=
  WOWII169.conjecture169 G h

end WOWII169.Palomar
