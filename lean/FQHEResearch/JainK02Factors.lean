import FQHEResearch.JainK02Rows
import FQHEResearch.JainA05DetectorCoeff

/-! Row factors act after differentiation. An individual high zero
suppresses a detector coefficient even before summing the determinant. -/

open Polynomial
namespace FQHEResearch.JainK02Factors
open JainK01Tensor JainK02Sweep JainA02RelativeIdeal
open JainA05Detector (shift high_coeff shift_X shift_C)

variable {q : ℕ}

noncomputable def post (g : ℂ[X]) (R : Op) : Op := ⟨g*R.a,g*R.b,g*R.c⟩

theorem apply_post (g : ℂ[X]) (R : Op) (f : ℂ[X]) :
    applyOp (post g R) f = g * applyOp R f := by
  simp only [applyOp,chargedQPRowAction,post,mul_add,mul_assoc]

theorem product_mul (f g : Index q → ℂ[X]) :
    product (fun i => f i * g i) = product f * product g := by
  simp only [product,chargedLiftRow,eval₂_mul,Finset.prod_mul_distrib]

theorem sweep_post (g : Index q → ℂ[X]) (R : Index q → Op) (F : P q) :
    sweep (fun i => post (g i) (R i)) F = product g * sweep R F := by
  induction F using MvPolynomial.induction_on' with
  | add _ _ h k => rw [map_add,h,k,map_add,mul_add]
  | monomial d c =>
    rw [product_monomial,map_smul,map_smul,sweep_product,sweep_product]
    simp only [apply_post,product_mul,mul_smul_comm]

def High (w : ℂ) (d : ℕ) (R : Op) : Prop :=
  ∀ f, (X-C w)^d ∣ applyOp R f

theorem high_post {w : ℂ} {d : ℕ} {g : ℂ[X]} (hg : (X-C w)^d ∣ g) (R : Op) :
    High w d (post g R) := by
  intro f
  rw [apply_post]
  exact dvd_mul_of_dvd_left hg _

theorem factor_sweep (R : Index q → Op) (i : Index q) {w : ℂ} {d : ℕ}
    (h : High w d (R i)) (F : P q) :
    (MvPolynomial.X i-MvPolynomial.C w)^d ∣ sweep R F := by
  induction F using MvPolynomial.induction_on' with
  | add _ _ h k => rw [map_add]; exact dvd_add h k
  | monomial b c =>
    rw [product_monomial,map_smul,sweep_product,Algebra.smul_def]
    apply dvd_mul_of_dvd_right
    apply dvd_trans _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    obtain ⟨f,hf⟩ := h (X^(b i))
    dsimp only
    rw [hf]
    simp only [chargedLiftRow,eval₂_mul,eval₂_pow,eval₂_sub,eval₂_X,eval₂_C]
    exact dvd_mul_right _ _

theorem missed (R : Index q → Op) (i : Index q) {z : Index q → ℂ} {d : ℕ}
    (h : High (z i) d (R i)) (F : P q) (a : JainA05RankStability.Exterior.Exp q)
    (ha : a i < d) : MvPolynomial.coeff a (shift z (sweep R F)) = 0 := by
  obtain ⟨g,hg⟩ := factor_sweep R i h F
  rw [hg,map_mul,map_pow,JainA05Detector.shift_diff]
  exact high_coeff a i _ ha

end FQHEResearch.JainK02Factors
