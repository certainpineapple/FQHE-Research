import FQHEResearch.ChargedC01Parameter

/-! Extraction of the square-free top coefficient. Higher powers of
any one parameter disappear, as do terms independent of a parameter. -/

open MvPolynomial Function
namespace FQHEResearch.ChargedC01
noncomputable section

variable {r : ℕ}

def valueMap (r : ℕ) : MvPolynomial (Fin r) ℂ →ₗ[ℂ] Scalar r where
  toFun a u := eval u a
  map_add' a b := funext fun _ => map_add _ _ _
  map_smul' c a := funext fun u => by simp [Algebra.smul_def,algebraMap_eq]

theorem valueMap_left (r : ℕ) :
    ∃ L : Scalar r →ₗ[ℂ] MvPolynomial (Fin r) ℂ, L.comp (valueMap r) = LinearMap.id := by
  apply LinearMap.exists_leftInverse_of_injective
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  exact chargedMv_eval_zero _ fun u => congrFun hf u

def ones (r : ℕ) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

def jet (r : ℕ) : Scalar r →ₗ[ℂ] ℂ :=
  (lcoeff ℂ (ones r)).comp (valueMap_left r).choose

theorem jet_eval (f : MvPolynomial (Fin r) ℂ) :
    jet r (fun u => eval u f) = coeff (ones r) f := by
  have h := LinearMap.congr_fun (valueMap_left r).choose_spec f
  exact congrArg (lcoeff ℂ (ones r)) h

theorem jet_square (i : Fin r) {f : Scalar r} (h : Regular f) :
    jet r (fun u => u i ^ 2 * f u) = 0 := by
  obtain ⟨a,ha⟩ := h
  have he : (fun u => u i ^ 2 * f u) = fun u => eval u (X i ^ 2 * a) := by
    ext u
    rw [map_mul,map_pow,eval_X,ha]
  have hn : ¬ Finsupp.single i 2 ≤ ones r := by
    intro hl
    have hi := hl i
    rw [Finsupp.single_eq_same] at hi
    exact (by decide : ¬ 2 ≤ 1) hi
  rw [he,jet_eval,X_pow_eq_monomial,coeff_monomial_mul',if_neg hn]

theorem jet_top {f : Scalar r} (h : Regular f) :
    jet r (fun u => (∏ i, u i) * f u) = f 0 := by
  obtain ⟨a,ha⟩ := h
  have he : (fun u => (∏ i, u i) * f u) =
      fun u => eval u (monomial (ones r) 1 * a) := by
    ext u
    rw [map_mul,ha,eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
    simp [ones]
  rw [he,jet_eval,coeff_monomial_mul',if_pos le_rfl,tsub_self,one_mul,← ha,
    eval_zero,constantCoeff_eq]

theorem jet_missing (i : Fin r) {f : Scalar r} (h : Regular f)
    (hi : ∀ u, f (update u i 0) = f u) : jet r f = 0 := by
  obtain ⟨a,ha⟩ := h
  have he : f = fun u => eval (update u i 0) a := funext fun u => by rw [ha,hi]
  rw [he]
  clear he hi ha
  induction a using MvPolynomial.induction_on' with
  | add a b ia ib =>
    simp only [map_add]
    exact (map_add (jet r) _ _).trans (by rw [ia,ib,add_zero])
  | monomial d c =>
    by_cases hd : d i = 0
    · have he (u : Args r) : eval (update u i 0) (monomial d c) = eval u (monomial d c) := by
        rw [eval_monomial,eval_monomial]
        apply congrArg (c * ·)
        apply Finset.prod_congr rfl
        intro j hj
        change update u i 0 j ^ d j = u j ^ d j
        rw [update_of_ne (show j ≠ i by rintro rfl; exact Finsupp.mem_support_iff.mp hj hd)]
      have hn : d ≠ ones r := by rintro rfl; exact one_ne_zero hd
      simp_rw [he,jet_eval,coeff_monomial,if_neg hn]
    · have he (u : Args r) : eval (update u i 0) (monomial d c) = 0 := by
        rw [eval_monomial,Finsupp.prod,Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hd)]
        · exact mul_zero _
        · rw [update_self,zero_pow hd]
      simp_rw [he]
      exact map_zero _

end
end FQHEResearch.ChargedC01
