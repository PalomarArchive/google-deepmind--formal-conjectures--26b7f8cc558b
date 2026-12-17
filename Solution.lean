module

public import WOWII190

/-!
# Complete Machine-Checked Solution for WOWII Conjecture #190

Proves `WOWII190.Palomar.wowii_190_all_connected` and
`WOWII190.Palomar.conjecture190_uncond` unconditionally via
`WOWII190.Theorem_Master` with zero `sorry` and standard axioms only.
-/

@[expose] public section

namespace WOWII190.Palomar

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem wowii_190_all_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G :=
  WOWII190.wowii_190_all_connected G hConn hG

theorem conjecture190_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G :=
  WOWII190.conjecture190_uncond G hConn hG

end WOWII190.Palomar
