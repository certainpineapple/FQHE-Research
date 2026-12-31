import FQHEResearch.JainK02Lead
import FQHEResearch.JainK02Taylor
import FQHEResearch.JainA05DetectorCount

/-! H1. Move the nine-particle test to an arbitrary complex
centre. Translation acts before taking any Taylor coefficient. -/

open Polynomial
namespace FQHEResearch.JainK02Translate
open JainK01Tensor JainK01Alternant JainK02Lead JainK02Sweep JainK02Test
open JainK01Rows (Label)
open JainA02PhysicalDelta JainA02RelativeIdeal JainA05Detector JainDifferencePrime

variable {q : ℕ}

theorem lift_shift (z : Index q → ℂ) (i : Index q) (g : ℂ[X]) :
    shift z (chargedLiftRow i g) = chargedLiftRow i (taylor (z i) g) := by
  induction g using Polynomial.induction_on' with
  | add g f a b =>
    simp only [chargedLiftRow,taylor] at a b
    simp only [chargedLiftRow,taylor,eval₂_add,map_add,a,b,add_comp]
  | monomial d c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [taylor,chargedLiftRow,mul_comp,pow_comp,eval₂_mul,eval₂_pow,eval₂_add,add_comm]

theorem product_shift (z : Index q → ℂ) (g : Index q → ℂ[X]) :
    shift z (product g) = product (fun i => taylor (z i) (g i)) := by
  simp only [product,map_prod,lift_shift]

theorem delta_shift (w : ℂ) :
    shift (fun _ : Index q => w) (Delta q) = Delta q := by
  simp [Delta,difference,map_prod]

noncomputable def centered (w : ℂ) (a : Label) : Op :=
  lead a.2 ((X-C w)^a.1)

theorem shift_centered (w : ℂ) (a : Index q → Label) (F : P q) :
    coordinates q (shift (fun _ => w) (sweep (centered w ∘ a) F)) =
      applyRows (JainK02Before.pre ∘ a) (shift (fun _ => w) F) := by
  have hg (l : Label) : taylor w ((X-C w)^l.1) = X^l.1 := by
    simp [taylor,pow_comp,sub_comp]
  let R := fun i => lead (a i).2 (X^(a i).1)
  have hr : matrix ∘ R = JainK02Before.pre ∘ a := funext (fun i => matrix_lead (a i))
  rw [← hr,← sweep_coeff]
  congr 1
  induction F using MvPolynomial.induction_on' with
  | add f g h k => rw [map_add,map_add,h,k,map_add,map_add]
  | monomial d c =>
    rw [product_monomial,map_smul,map_smul,map_smul,map_smul,
      sweep_product,product_shift,product_shift,sweep_product]
    simp only [R,Function.comp_apply,centered,taylor_apply_lead,hg]

noncomputable def test (w : ℂ) : P 8 →ₗ[ℂ] ℂ where
  toFun F := select (alt 8 2 (coordinates 8 (shift (fun _ => w) F)))
  map_add' F G := by simp only [map_add]
  map_smul' c F := by simp only [map_smul,RingHom.id_apply]

theorem test_apply (w : ℂ) (F : P 8) :
    test w F = select (alt 8 2 (coordinates 8 (shift (fun _ => w) F))) := rfl

theorem test_eq (w : ℂ) (a : Index 8 → Label) (G : P 8) :
    test w (sweep (centered w ∘ a) (Delta 8 ^ 2 * G)) =
      JainK02Taylor.read a (Delta 8 ^ 2 * shift (fun _ => w) G) := by
  have he (H : P 8) := shift_centered w a H
  have he' : shift (fun _ : Index 8 => w) (Delta 8 ^ 2 * G) =
      Delta 8 ^ 2 * shift (fun _ => w) G := by rw [map_mul,map_pow,delta_shift]
  exact (test_apply w _).trans (congrArg (fun v => select (alt 8 2 v))
    ((he _).trans (congrArg (applyRows (JainK02Before.pre ∘ a)) he')))

end FQHEResearch.JainK02Translate
