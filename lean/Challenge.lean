import Behrend4cTorus

namespace Challenge

open Behrend4cTorus.Q
open Behrend4cTorus.Behrend4cNewRecord
open Behrend4cTorus.BregmanAndTorus

/-- 1. NEW ALL-TIME WORLD RECORD BEHREND 4c (`λ = 580518347/10^9`, `C_{4c} < 2.505332603`,
    `C_{nat} < 2.085826212`) strictly beating `2.505332615` and Alex Gu PR `#840` (`2.505333822`)! -/
theorem new_behrend_4c_world_record :
    (qPriorLam <q qLam) ∧ (qTargetC4c <q qPriorC4c) ∧
    (ofNat 8 * lnInvLamUB <q qTargetC4c * qTargetC4c * ln2LB) ∧
    (ofNat 8 * lnInvLamUB <q qTargetCnat * qTargetCnat) := by
  sorry

/-- 2. Uniform-Measure Bregman Zero-Hessian Trap (`GA07`) + 4-AP Carry Laws + Exact 1D Reducible Law `M(2h+1, 1) = h + 1`. -/
theorem bregman_trap_and_reducible_torus :
    (∀ (h : Nat) (v : Nat → Rat), rsum v (2 * h + 1) = 0 → bregmanHessianE3 (2 * h + 1) v = 0) ∧
    (∀ h : Nat, (rangeFrom 0 (h + 1)).length = h + 1 ∧ IsPeelingOrder (2 * h + 1) (rangeFrom 0 (h + 1))) ∧
    (∀ (h p : Nat) (rest : List Nat),
      (p :: rest).Nodup → IsPeelingOrder (2 * h + 1) (p :: rest) →
      (∀ x ∈ rest, x < 2 * h + 1) → (p :: rest).length ≤ h + 1) := by
  sorry

end Challenge
