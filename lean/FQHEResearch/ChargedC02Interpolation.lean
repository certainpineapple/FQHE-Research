import FQHEResearch.ChargedWFreshContraction

/-! Paper II, (B.47)–(B.52). After the common denominators have
been cleared, ordinary one-variable interpolation replaces the
rational residue theorem. -/

open Polynomial
namespace FQHEResearch.ChargedC02

variable {S : Finset ℂ} {t u : ℂ}

theorem neg_fixed {x : ℂ} (h : -x = x) : x = 0 := by
  have hz : (2 : ℂ) * x = 0 := by rw [two_mul,← sub_neg_eq_add,h,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem constant_quotient (f : ℂ[X]) (hd : f.natDegree ≤ S.card)
    (hz : ∀ w ∈ S, f.eval w = 0) :
    ∃ c : ℂ, ∀ x, f.eval x = (chargedCenterProduct S).eval x * c := by
  obtain ⟨g,hg,h⟩ := chargedCenterProduct_division_bound S f (S.card+1) hz
    (by omega) (by omega)
  have hc := eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)
  refine ⟨g.coeff 0,fun x => ?_⟩
  rw [hg,eval_mul]
  congr 1
  exact (congrArg (eval x) hc).trans eval_C

theorem grid_zero (K : ℂ → ℂ[X]) (hd : ∀ x, (K x).natDegree ≤ S.card)
    (hs : ∀ x y, (K x).eval y = (K y).eval x)
    (hz : ∀ x ∈ S, ∀ y ∈ S, (K x).eval y = 0)
    (ht : t ∉ S) (hu : u ∉ S) (h₁ : (K t).eval t = 0) (h₂ : (K u).eval u = 0) :
    (K t).eval u = 0 := by
  let W := chargedCenterProduct S
  let f := C (W.eval u)*K t - C (W.eval t)*K u
  have hf : f.natDegree ≤ S.card :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hd _))
      ((natDegree_C_mul_le _ _).trans (hd _)))
  have h0 (w : ℂ) (hw : w ∈ S) : f.eval w = 0 := by
    obtain ⟨c,hc⟩ := constant_quotient _ (hd w) (hz w hw)
    unfold f
    rw [eval_sub,eval_mul,eval_mul,eval_C,eval_C,hs t w,hs u w,hc,hc]
    unfold W
    ring
  obtain ⟨c,hc⟩ := constant_quotient _ hf h0
  have h₃ := hc t
  have h₄ := hc u
  change _ = W.eval t * c at h₃
  change _ = W.eval u * c at h₄
  simp only [f,eval_sub,eval_mul,eval_C,h₁,h₂,hs u t,zero_mul,mul_zero,sub_zero,zero_sub] at h₃ h₄
  have he := mul_left_cancel₀ (chargedCenterProduct_eval_ne_zero_off S u hu) h₄
  rw [← mul_neg] at h₃
  have he' := mul_left_cancel₀ (chargedCenterProduct_eval_ne_zero_off S t ht) h₃
  exact (neg_fixed (he'.trans he.symm))

/-- The alternating numerator is divided by y−x. Its diagonal
values are the first derivatives in the second variable. -/
theorem diagonal_test (H : ℂ → ℂ[X]) (hd : ∀ x, (H x).natDegree ≤ S.card+1)
    (ha : ∀ x y, (H x).eval y = -(H y).eval x)
    (hz : ∀ x ∈ S, ∀ y ∈ S, (H x).eval y = 0)
    (hj : ∀ x ∈ S, (H x).derivative.eval x = 0)
    (ht : t ∉ S) (hu : u ∉ S)
    (h₁ : (H t).derivative.eval t = 0) (h₂ : (H u).derivative.eval u = 0) :
    (H t).eval u = 0 := by
  have h (x : ℂ) : X-C x ∣ H x := by
    rw [dvd_iff_isRoot,IsRoot]
    exact neg_fixed (ha x x).symm
  choose K hK using h
  have hdeg (x : ℂ) : (K x).natDegree ≤ S.card := by
    by_cases hn : K x = 0
    · simp [hn]
    have := hd x
    rw [hK,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at this
    omega
  have he (x y : ℂ) : (H x).eval y = (y-x)*(K x).eval y := by
    rw [hK,eval_mul,eval_sub,eval_X,eval_C]
  have hj' (x : ℂ) : (H x).derivative.eval x = (K x).eval x := by
    rw [hK,derivative_mul]
    simp
  have hs (x y : ℂ) : (K x).eval y = (K y).eval x := by
    by_cases hxy : y = x
    · rw [hxy]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    rw [← he,ha,he,← neg_mul,neg_sub]
  have h0 (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ S) : (K x).eval y = 0 := by
    by_cases hxy : y = x
    · rw [hxy,← hj',hj x hx]
    exact (mul_eq_zero.mp ((he x y).symm.trans (hz x hx y hy))).resolve_left (sub_ne_zero.mpr hxy)
  rw [hj'] at h₁ h₂
  rw [he,grid_zero K hdeg hs h0 ht hu h₁ h₂,mul_zero]

end FQHEResearch.ChargedC02
