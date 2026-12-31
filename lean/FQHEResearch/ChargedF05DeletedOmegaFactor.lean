import FQHEResearch.ChargedF05DeletedSeedRead
import FQHEResearch.ChargedF05Amplitude

/-! Exact physical readout factor for the deleted large witness.
The gap has the even power 4p+2+2(n+1), while the surviving
singletons carry exactly Delta^(p+1). -/
open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA02PhysicalDelta JainA05RowPermutation OrderJump JainA02RelativeIdeal

variable {n p : ℕ}

theorem pair_pinned (w x : ℂ) :
    chargedPairSpecialize n w (pinned (n+2) x) = C ((w-x)^2)*pinned n x := by
  rw [pinned,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [map_mul,map_prod,map_sub,chargedPairSpecialize_X_zero,
    Fin.succ_zero_eq_one,chargedPairSpecialize_X_one,chargedPairSpecialize_X_tail,
    chargedPairSpecialize_C,map_pow,pow_two]
  unfold pinned
  ring

theorem distinctRead_delta (n : ℕ) (x u v : ℂ) :
    distinctRead n x u v (Delta (n+3)) =
      C ((u-x)*(v-x)*(v-u)) *
        (pinned (n+1) x * pinned (n+1) u * pinned (n+1) v) *
          (chargedVandermonde : V (n+1)) := by
  unfold distinctRead
  rw [← charged_eq_Delta,chargedResidueHeadSpecialize_delta]
  change pin (n+1) v (pin (n+2) u
    (pinned (n+3) x * (chargedVandermonde : V (n+3)))) = _
  rw [map_mul,pin_pinned,chargedResidueHeadSpecialize_delta]
  change pin (n+1) v ((C (u-x)*pinned (n+2) x) *
    (pinned (n+2) u * (chargedVandermonde : V (n+2)))) = _
  rw [map_mul,map_mul,chargedResidueHeadSpecialize_C,pin_pinned,
    map_mul,pin_pinned,chargedResidueHeadSpecialize_delta]
  simp only [map_mul]
  unfold pinned
  ring

def deletedOmega (n p : ℕ) (x : ℂ) : P (n+4) :=
  pin (n+5) x (omega (n+3) p)

def deletedQuotient (n p : ℕ) (x : ℂ) : V (n+5) :=
  pinned (n+5) x^(p-1) * pin (n+5) x (symSeed (n+3))

theorem deletedOmega_factor (n p : ℕ) (x : ℂ) :
    deletedOmega n p x = (chargedVandermonde : V (n+5))^(p-1) *
      deletedQuotient n p x := by
  rw [deletedOmega,omega,map_mul,map_pow,← charged_eq_Delta,
    chargedResidueHeadSpecialize_delta,mul_pow]
  unfold deletedQuotient pinned
  ring

theorem deletedQuotient_read (n p : ℕ) (x u v : ℂ) :
    chargedPairSpecialize (n+1) v
      (chargedPairSpecialize (n+3) u (deletedQuotient n p x)) =
      (C ((u-x)^2)^ (p-1) * C ((v-x)^2)^(p-1) *
        pinned (n+1) x^(p-1)) * deletedRead n x u v (symSeed (n+3)) := by
  rw [deletedQuotient,map_mul,map_pow,pair_pinned,map_mul,map_pow,map_mul,
    chargedPairSpecialize_C,map_pow,pair_pinned,mul_pow]
  unfold deletedRead
  ring

end FQHEResearch.OrbitalWindow.Mark
