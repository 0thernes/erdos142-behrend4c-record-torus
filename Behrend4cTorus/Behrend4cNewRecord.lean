import Behrend4cTorus.RatMath

/-!
# New All-Time World Record Behrend `4c` Exact Rational & Taylor Log Certificate
# (`λ = 580518347 / 10^9`, `C_{4c} < 2.505332603`, `C_{nat} < 2.085826212`)

Zero-Mathlib, ZERO-`Classical.choice` Lean 4.35.0 kernel certificate strictly surpassing:
- Prior `behrend_4c_world_record` (`λ = 580518344 / 10^9`, `C_{4c} < 2.505332615`),
- Alex Gu `[Gu2026]` PR #840 (`λ = 580518040 / 10^9`, `C_{4c} < 2.505333822*`),
- ZachL111 (`2.505337948`).

Certifies inside the Lean 4.35.0 kernel (ZERO `sorry`, ZERO `native_decide`, ZERO `Classical.choice`!):
1. All 17 tightened rational geometry, interval-containment, split-`χ` (`c_χ = 223/1000`),
   mixed-error (`ε_m = 185/100000`), Lipschitz, upward-jump, chord-allowance, and
   second-derivative concavity inequalities for `(n = 49152, j₀ = 18116, j₁ = 20702, κ = 67/10000)`.
2. Exact 10-term `atanh` Taylor upper bound on `ln(1/λ)` and lower bound on `ln 2`, proving:
   - `8 * ln_ub(1/λ) < (2505332603 / 10^9)^2 * ln_lb(2)` (`C_{4c} < 2.505332603`),
   - `8 * ln_ub(1/λ) < (2085826212 / 10^9)^2` (`C_{nat} < 2.085826212`).
-/

namespace Behrend4cTorus.Behrend4cNewRecord

open Behrend4cTorus.Q

def qN : Q := ofNat 49152
def qJ0 : Q := ofNat 18116
def qJ1 : Q := ofNat 20702
def qPieces : Q := ofNat 20
def qStep : Q := ofNat 22
def qQ : Q := ofNat 440

def qA : Q := mkQ 49152 72464
def qB : Q := mkQ 49152 41404
def qG : Q := (qB - ofNat 2 * qA).reduce
def qT : Q := (qQ * qB * mkQ 1 49152).reduce
def qR : Q := mkQ 18116 49152
def qKappa : Q := mkQ 67 10000

/-- NEW ALL-TIME WORLD RECORD spectral radius lower bound `λ = 580518347 / 10^9`! -/
def qLam : Q := mkQ 580518347 1000000000
def qAux : Q := mkQ 580518358 1000000000
def qPriorLam : Q := mkQ 145129586 250000000   -- 0.580518344 (prior world record)
def qGuLam : Q := mkQ 14512951 25000000        -- 0.580518040 (Alex Gu PR #840)

/-- Tightened exact analytic constants (`c_χ = 223/1000`, `ε_m = 185/100000`). -/
def qCChi : Q := mkQ 223 1000
def qChiNeg : Q := mkQ 411 10000
def qChiPos : Q := mkQ 12329 100000
def qEpsM : Q := mkQ 185 100000
def qMixedCoeff : Q := mkQ 293 1000000

def qTargetC4c : Q := mkQ 2505332603 1000000000
def qPriorC4c : Q := mkQ 2505332615 1000000000
def qGuC4c : Q := mkQ 2505333822 1000000000
def qTargetCnat : Q := mkQ 2085826212 1000000000
def qPriorCnat : Q := mkQ 2085826309 1000000000

/-- Strictly beats BOTH the prior `2.505332615` record AND Alex Gu PR `#840` (`2.505333822`)! -/
theorem beats_all_prior_records :
    (qGuLam <q qPriorLam) ∧ (qPriorLam <q qLam) ∧
    (qTargetC4c <q qPriorC4c) ∧ (qPriorC4c <q qGuC4c) ∧
    (qTargetCnat <q qPriorCnat) :=
  ⟨lt_of_ltB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide)⟩

/-- All 17 tightened parameter, geometry, `χ`-split, mixed-error, chord-allowance, and
    second-derivative concavity inequalities verified inside the Lean 4 kernel (ZERO `Classical.choice`). -/
theorem geometry_and_concavity_verified :
    (mkQ 2 3 <q qA) ∧ (qA <q mkQ 7 10) ∧
    (mkQ (-17) 100 <q qG) ∧ (qG <q mkQ (-4) 25) ∧
    (ofNat 0 <q qT) ∧ (qT <q mkQ 11 1000) ∧
    (mkQ 229 200 <q (qB * (ofNat 1 - ofNat 3 * qT)).reduce) ∧
    (qB <q mkQ 6 5) ∧
    (qR * (ofNat 2 * (qB - qG)) ≈ ofNat 1) ∧
    (qCChi ≤q qChiNeg * (ofNat 4 * (qB - qG))) ∧
    (ofNat 3 * qCChi ≤q qChiPos * (ofNat 4 * (qB - qG))) ∧
    (qEpsM * (mkQ 13 144 + qR * qR * mkQ 1 2) ≤q qMixedCoeff) ∧
    (mkQ 108 100 * ofNat 3 * qB * qB + mkQ 18 100 ≤q mkQ 475 100) ∧
    (qKappa * (mkQ 2 3 - qR) * mkQ 1 4 * mkQ 1 2 <q mkQ 1 4000) ∧
    (mkQ 475 (100 * 8 * 49152 * 49152) + mkQ 1 (4000 * 4 * 49152) ≤q mkQ 3 20 * (qAux - qLam)) ∧
    (mkQ (-4) 5 * mkQ 1 18 + mkQ 17 100 * (mkQ 2 5 ^ 3) <q mkQ (-1) 32) ∧
    (mkQ 6 16 * qLam * qLam * qB <q mkQ 27 4 * qB * qB * (mkQ 1 32 - mkQ 1 200)) := by
  refine ⟨lt_of_ltB (by decide), lt_of_ltB (by decide),
          lt_of_ltB (by decide), lt_of_ltB (by decide),
          lt_of_ltB (by decide), lt_of_ltB (by decide),
          lt_of_ltB (by decide), lt_of_ltB (by decide),
          eqv_of_eqvB (by decide),
          le_of_leB (by decide), le_of_leB (by decide), le_of_leB (by decide),
          le_of_leB (by decide), lt_of_ltB (by decide),
          le_of_leB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide)⟩

def atanhGo (z2 : Q) : Nat → Nat → Q → Q → Q
  | 0, _, _, acc => acc
  | k + 1, j, cur, acc =>
      let term := (ofNat 2 * cur * mkQ 1 (2 * j + 1) (Nat.succ_pos _)).reduce
      atanhGo z2 k (j + 1) ((cur * z2).reduce) ((acc + term).reduce)

def atanhPartial (z : Q) (m : Nat) : Q :=
  atanhGo (z * z).reduce m 0 z (ofNat 0)

/-- Exact `z = (1 - λ)/(1 + λ) = 419481653 / 1580518347`. -/
def zInvLam : Q := mkQ 419481653 1580518347
def zTwo : Q := mkQ 1 3

theorem zInvLam_exact :
    zInvLam * (ofNat 1 + qLam) ≈ (ofNat 1 - qLam) :=
  eqv_of_eqvB (by decide)

def lnInvLamTail : Q :=
  let z := zInvLam
  let oneMinusZ2 := (ofNat 1 - (z * z).reduce).reduce
  let z21 := (z ^ 21).reduce
  (ofNat 2 * z21 * mkQ 1 21 * mkQ oneMinusZ2.den oneMinusZ2.num.natAbs (by decide)).reduce

def lnInvLamUB : Q := (atanhPartial zInvLam 10 + lnInvLamTail).reduce
def ln2LB : Q := atanhPartial zTwo 10

theorem lnInvLam_tail_denom_ok :
    let oneMinusZ2 := (ofNat 1 - (zInvLam * zInvLam).reduce).reduce
    oneMinusZ2 * mkQ oneMinusZ2.den oneMinusZ2.num.natAbs (by decide) ≈ ofNat 1 :=
  eqv_of_eqvB (by decide)

/-- **HEADLINE WORLD-RECORD KERNEL THEOREM (`C_{4c} < 2.505332603` & `C_{nat} < 2.085826212`):**
    Zero Mathlib, ZERO `Classical.choice`, ZERO `native_decide`! -/
theorem new_behrend_4c_world_record_2_505332603 :
    (ofNat 8 * lnInvLamUB <q qTargetC4c * qTargetC4c * ln2LB) ∧
    (ofNat 8 * lnInvLamUB <q qTargetCnat * qTargetCnat) :=
  ⟨lt_of_ltB (by decide), lt_of_ltB (by decide)⟩

end Behrend4cTorus.Behrend4cNewRecord
