import Behrend4cTorus

namespace Challenge

open Behrend4cTorus.Q
open Behrend4cTorus.Behrend4cNewRecord
open Behrend4cTorus.BregmanAndTorus

theorem new_behrend_4c_world_record :
    (qPriorLam <q qLam) ∧ (qTargetC4c <q qPriorC4c) ∧
    (ofNat 8 * lnInvLamUB <q qTargetC4c * qTargetC4c * ln2LB) ∧
    (ofNat 8 * lnInvLamUB <q qTargetCnat * qTargetCnat) := by
  exact ⟨beats_all_prior_records.2.1,
         beats_all_prior_records.2.2.1,
         new_behrend_4c_world_record_2_505332603.1,
         new_behrend_4c_world_record_2_505332603.2⟩

theorem bregman_trap_and_reducible_torus :
    (∀ (h : Nat) (v : Nat → Rat), rsum v (2 * h + 1) = 0 → bregmanHessianE3 (2 * h + 1) v = 0) ∧
    (∀ h : Nat, (rangeFrom 0 (h + 1)).length = h + 1 ∧ IsPeelingOrder (2 * h + 1) (rangeFrom 0 (h + 1))) ∧
    (∀ (h p : Nat) (rest : List Nat),
      (p :: rest).Nodup → IsPeelingOrder (2 * h + 1) (p :: rest) →
      (∀ x ∈ rest, x < 2 * h + 1) → (p :: rest).length ≤ h + 1) := by
  exact ⟨fun h v hv => bregman_uniform_zero_hessian_trap h v hv,
         fun h => half_interval_midpoint_reducible h,
         fun h p rest hnd hpeel hlt => reducible_1d_upper_bound h p rest hnd hpeel hlt⟩

end Challenge
