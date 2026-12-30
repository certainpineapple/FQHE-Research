import FQHEResearch.ChargedB03Maximum

/-! Complete exclusion of the three-singleton layer for k ≥ 3
under the local congruence. Both real and imaginary parts obey
the same equation with positive real coefficients. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge

variable {k : ℕ} {A : RPoly k 3} {γ : ℝ} {i j : Fin k}

theorem coeff_trans (i r : Fin k) (P : Centers k) (d : Powers k) :
    coeff d (rename (Equiv.swap i r) P) = coeff (trans i r d) P := by
  have ht : trans i r (trans i r d) = d := by
    ext l
    rw [trans_apply,trans_apply]
    simp
  exact (congrArg (fun x => coeff x (rename (Equiv.swap i r) P)) ht.symm).trans
    (coeff_rename_mapDomain _ (Equiv.swap i r).injective P (trans i r d))

theorem Balanced.double_zero (B : Balanced 1 γ A) (hk : 3 ≤ k) (hij : i ≠ j) :
    triple A i j i = 0 := by
  let P := triple A i j i
  have hv (φ : ℂ →+ ℝ) (hφ : ∀ z, φ (2*(γ:ℂ)*z) = 2*γ*φ z) (d) : φ (coeff d P) = 0 := by
    have H : ScalarEq γ i j (fun e => φ (coeff e P)) := by
      intro e
      have he := congrArg (fun F => φ (coeff e F)) (B.equation hij)
      simp only [coeff_add,coeff_C_mul,coeff_sum,coeff_trans,coeff_zero,
        map_zero,map_add,map_sum,hφ] at he
      exact he
    apply H.vanish B.large hk hij (S:=P.support) _ _ d
    · intro e he
      exact mem_support_iff.mpr (fun hz => he (by rw [hz,map_zero]))
    · intro e he r
      exact (monomial_le_degreeOf r he).trans (B.linear hij i r)
  change P = 0
  ext d
  rw [coeff_zero]
  apply Complex.ext
  · exact hv Complex.reAddGroupHom (by
      intro z; simp [Complex.mul_re,Complex.mul_im]) d
  · exact hv Complex.imAddGroupHom (by
      intro z; simp [Complex.mul_re,Complex.mul_im]) d

theorem Balanced.triple_zero (B : Balanced 1 γ A) (hk : 3 ≤ k) (hij : i ≠ j) (r : Fin k) :
    triple A i j r = 0 := by
  by_cases hir : i = r
  · rw [← hir,B.double_zero hk hij]
  by_cases hjr : j = r
  · have he := B.triple_swap hij i
    rw [Equiv.swap_apply_left,B.double_zero hk hij,map_zero] at he
    exact hjr ▸ he.symm
  have he := B.project hij hir hjr
  rw [B.double_zero hk hij,map_zero,zero_add] at he
  have hg : γ ≠ 0 := (lt_trans zero_lt_one B.large).ne'
  exact (mul_eq_zero.mp he.symm).resolve_left (C_ne_zero.mpr (mul_ne_zero
    (by norm_num) (by exact_mod_cast hg)))

theorem Balanced.three_zero (B : Balanced 1 γ A) (hk : 3 ≤ k) : A = 0 := by
  apply B.toLayer.ext
  intro a ha
  rw [B.factor ha]
  apply mul_eq_zero_of_right
  have he : a = tri (a 0) (a 1) (a 2) := by
    funext t
    fin_cases t <;> rfl
  by_cases h : a 0 = a 1
  · have h' : a 0 ≠ a 2 := by
      intro h'
      have hu : occ a (a 0) ≤ 2 := ha _
      conv_lhs at hu => enter [1]; rw [he]
      simp [tri_occ,← h,← h'] at hu
    rw [he]
    refine (B.toLayer.reorder (b:=tri (a 0) (a 2) (a 1)) ?_).trans (B.triple_zero hk h' _)
    intro r
    rw [tri_occ,tri_occ]
    omega
  rw [he]
  exact B.triple_zero hk h _

end FQHEResearch.SingleHole
