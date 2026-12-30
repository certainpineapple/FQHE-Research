import FQHEResearch.ChargedC02Matching

/-! Interpolate prescribed values of the two centre probes. The left
and right multipliers act by an invertible triangular change at each node. -/

open Polynomial
namespace FQHEResearch.ChargedC02
open ChargedC01 JainA05LocalRows
noncomputable section

variable {k m : ℕ} {z : Fin k → ℂ} {κ κ₀ c : ℂ}

theorem prescribe (hz : Function.Injective z) (v : Fin k → ℂ) :
    ∃ F : ℂ[X], chargedCoeffBound k F ∧ ∀ i, F.eval (z i) = v i := by
  classical
  let W := Finset.univ.image z
  let R (i) := chargedCenterProduct (W.erase (z i))
  have he (i) : z i ∈ W := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hn (i) : (R i).eval (z i) ≠ 0 :=
    chargedCenterProduct_eval_ne_zero_off _ _ (Finset.not_mem_erase _ _)
  refine ⟨∑ i, C (v i / (R i).eval (z i)) * R i,?_,fun i => ?_⟩
  · intro j hj
    rw [finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt,mul_zero]
    unfold R
    rw [chargedCenterProduct_natDegree,Finset.card_erase_of_mem (he i),
      show W.card = k by simp [W,Finset.card_image_of_injective _ hz]]
    have := i.isLt
    omega
  · rw [eval_finset_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [eval_mul,eval_C,div_mul_cancel₀ _ (hn i)]
    intro j _ hj
    rw [eval_mul,chargedCenterProduct_eval_eq_zero _ _
      (Finset.mem_erase.mpr ⟨hz.ne hj.symm,he i⟩),mul_zero]

def orbital (κ₀ c : ℂ) (F G : ℂ[X]) : Row :=
  (C κ₀*F - C c*(G-X*F).derivative,G-X*F)

def shear (L Q : ℂ[X]) (c x : ℂ) : ℂ :=
  L.eval x * Q.derivative.eval x + c * (L.derivative.eval x * Q.eval x +
    L.eval x * Q.derivative.eval x)

theorem transform (L Q F G : ℂ[X]) (κ₀ κ c x : ℂ) :
    let R := JainA05RowProducts.leftMul L (JainA05RowProducts.rightMul Q (orbital κ₀ c F G))
    let b := G.eval x - x*F.eval x
    let h := L.eval x * Q.eval x
    valueF κ c x R = κ⁻¹ * (h * κ₀ * F.eval x + shear L Q c x * b) ∧
    valueB x R = h * b := by
  simp only [JainA05RowProducts.leftMul,JainA05RowProducts.rightMul,orbital,valueF,valueB,
    LinearMap.coe_mk,AddHom.coe_mk,derivative_mul,derivative_sub,eval_add,eval_sub,
    eval_mul,eval_X,eval_C,shear]
  constructor <;> ring

theorem prescribed_pair (hz : Function.Injective z) (hk : m+2 = k)
    (P κ c : ℂ) (hκ : κ ≠ 0) (hnz : P-c*(k:ℂ) ≠ 0) (L Q : ℂ[X])
    (hn : ∀ i, L.eval (z i) * Q.eval (z i) ≠ 0) (v w : Fin k → ℂ) :
    ∃ d ∈ chargedOriginalRowSpace m P, ∀ i,
      let R := JainA05RowProducts.leftMul L (JainA05RowProducts.rightMul Q d)
      valueF κ c (z i) R = v i ∧ valueB (z i) R = w i := by
  let h i := L.eval (z i) * Q.eval (z i)
  let b i := w i / h i
  let f i := (κ * v i - shear L Q c (z i) * b i) / (h i * (P-c*k))
  obtain ⟨F,hF,eF⟩ := prescribe hz f
  obtain ⟨G,hG,eG⟩ := prescribe hz (fun i => b i + z i * f i)
  refine ⟨orbital (P-c*k) c F G,?_,fun i => ?_⟩
  · subst k
    exact chargedPowerRow_fg_inverse_bound (m+1) P _ c F G rfl hF hG
  · obtain ⟨ha,hb⟩ := transform L Q F G (P-c*k) κ c (z i)
    have h1 : h i * (P-c*k) * f i = κ * v i - shear L Q c (z i) * b i :=
      mul_div_cancel₀ _ (mul_ne_zero (hn i) hnz)
    have h2 : h i * b i = w i := mul_div_cancel₀ _ (hn i)
    dsimp only
    rw [ha,hb,eG,eF,add_sub_cancel_right,h1,sub_add_cancel,inv_mul_cancel_left₀ hκ,h2]
    exact ⟨rfl,rfl⟩

end
end FQHEResearch.ChargedC02
