import FQHEResearch.ChargedF05Program
import FQHEResearch.ChargedF05TwoCenters

/-! The physical pair contractions with arbitrary centers. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05PairJet JainA05PairSweep JainA05PairSum JainA05LocalRows

variable {n p : ℕ}

def oneRead (p : ℕ) (w : ℂ) : V (n+3) →ₗ[ℂ] V (n+1) :=
  chargedPowerPairReduction p (n+1) w

def twoRead (p : ℕ) (u v : ℂ) : V (n+5) →ₗ[ℂ] V (n+1) :=
  (oneRead p v).comp (oneRead p u)

def cross (n p : ℕ) (u : ℂ) : V n := pinned n u^(2*p)

def oneInput (p : ℕ) (w : ℂ) : V (n+1) :=
  cross (n+1) p w * chargedVandermonde^p

def twoInput (p : ℕ) (u v : ℂ) : V (n+1) :=
  C ((v-u)^(4*p)) * (cross (n+1) p u * cross (n+1) p v * chargedVandermonde^p)

theorem spec_one (p : ℕ) (w : ℂ) :
    chargedPairSpecialize (n+1) w (chargedPowerPairSpectator p (n+1)) = oneInput p w := by
  rw [chargedPowerPairSpecialize_spectator,oneInput,cross,pinned,Finset.prod_pow]

theorem prep (p : ℕ) (u : ℂ) :
    chargedPairSpecialize (n+3) u (chargedPowerPairSpectator p (n+3)) =
      chargedDifference 0 1 ^ p * (chargedPowerPairSpectator p (n+1) * cross (n+3) p u) := by
  rw [spec_one,oneInput,chargedVandermonde_power_two_heads p (n+1)]
  ring

theorem spec_two (p : ℕ) (u v : ℂ) :
    chargedPairSpecialize (n+1) v (chargedPowerPairSpectator p (n+1) * cross (n+3) p u) =
      twoInput p u v := by
  have h : chargedPairSpecialize (n+1) v (pinned (n+3) u) =
      C (v-u) * (C (v-u) * pinned (n+1) u) := by
    rw [pinned,Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [pinned,map_mul,map_sub,map_prod,chargedPairSpecialize_X_zero,
      Fin.succ_zero_eq_one,chargedPairSpecialize_X_one,chargedPairSpecialize_X_tail,
      chargedPairSpecialize_C]
  rw [map_mul,spec_one,oneInput,cross,cross,map_pow,h,twoInput,map_pow,
    show 4*p = 2*p+2*p by omega,pow_add,mul_pow,mul_pow]
  unfold cross
  ring

theorem read_one (p : ℕ) (w : ℂ) (F : V (n+3)) :
    oneRead p w (chargedVandermonde^(p-1)*F) =
      ((p-1).factorial:ℂ) • (oneInput (p-1) w * chargedPairSpecialize (n+1) w F) := by
  rw [oneRead,chargedVandermonde_power_two_heads _ (n+1),mul_assoc,divided_jet,map_mul,spec_one]

theorem read_two (p : ℕ) (u v : ℂ) (F : V (n+5)) :
    twoRead p u v (chargedVandermonde^(p-1)*F) =
      ((p-1).factorial:ℂ)^2 • (twoInput (p-1) u v *
        chargedPairSpecialize (n+1) v (chargedPairSpecialize (n+3) u F)) := by
  rw [twoRead,LinearMap.comp_apply,oneRead,oneRead,
    chargedVandermonde_power_two_heads _ (n+3),mul_assoc,divided_jet,map_smul,map_mul,
    prep,mul_assoc,divided_jet,map_mul,spec_two,smul_smul,pow_two]

end FQHEResearch.OrbitalWindow.Mark
