import FQHEResearch.JainK02Factors
import FQHEResearch.JainK02Before


/-! (H.2) in polynomial coordinates. Arbitrary univariate factors
may be absorbed before differentiation, also in a shifted chart. -/

open Polynomial
namespace FQHEResearch.JainK02Lead
open JainK01Rows JainK01Tensor JainK02Rows JainK02Sweep JainK02Factors
open JainK02Before JainA02RelativeIdeal

variable {q : ℕ}

noncomputable def lead (r : Fin 3) (g : ℂ[X]) : Op :=
  if r = 0 then ⟨g,0,0⟩ else if r = 1 then ⟨g.derivative,g,0⟩
    else ⟨g.derivative.derivative,2*g.derivative,g⟩

theorem apply_lead (r : Fin 3) (g f : ℂ[X]) :
    applyOp (lead r g) f = derivative^[r.val] (g*f) := by
  fin_cases r <;> simp [applyOp,chargedQPRowAction,lead,Function.iterate_succ_apply,
    derivative_mul] <;> ring

theorem matrix_lead (l : Label) : matrix (lead l.2 (X^l.1)) = pre l := by
  funext b x
  rw [matrix,apply_lead,← pow_add,add_comm]
  change _ = ordinary (0,l.2) (b+l.1) x
  rw [ordinary_eq,pow_zero,one_mul]

theorem sweep_lead (r : Index q → Fin 3) (g h : Index q → ℂ[X]) (F : P q) :
    sweep (fun i => lead (r i) (g i * h i)) F =
      sweep (fun i => lead (r i) (g i)) (product h * F) := by
  induction F using MvPolynomial.induction_on' with
  | add f g a b => rw [mul_add,map_add,map_add,a,b]
  | monomial d c =>
    rw [product_monomial,mul_smul_comm,map_smul,map_smul,← product_mul,
      sweep_product,sweep_product]
    simp only [apply_lead,mul_assoc]

noncomputable def taylor (w : ℂ) (f : ℂ[X]) := f.comp (X + C w)

theorem taylor_mul (w : ℂ) (f g : ℂ[X]) : taylor w (f*g) = taylor w f * taylor w g :=
  mul_comp _ _ _

theorem taylor_deriv (w : ℂ) (f : ℂ[X]) (n : ℕ) :
    taylor w (derivative^[n] f) = derivative^[n] (taylor w f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    simp [taylor,derivative_comp]

theorem taylor_apply_lead (w : ℂ) (r : Fin 3) (g f : ℂ[X]) :
    taylor w (applyOp (lead r g) f) = applyOp (lead r (taylor w g)) (taylor w f) := by
  rw [apply_lead,taylor_deriv,taylor_mul,apply_lead]

end FQHEResearch.JainK02Lead
