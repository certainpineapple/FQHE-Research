import FQHEResearch.LaughlinE05TopSpan
import FQHEResearch.LaughlinE04Read

namespace FQHEResearch.LaughlinE05
open MvPolynomial Finset
open FQHEResearch.LaughlinE04
noncomputable section

variable {a m d L : ℕ}

theorem space_component {p : P a} (h : p ∈ space a d) (j : ℕ) :
    homogeneousComponent j p ∈ space a j := by
  have hh := space_homogeneous h
  by_cases he : j = d
  · subst j
    rw [show homogeneousComponent d p = p from hh.weightedHomogeneousComponent_same]
    exact h
  rw [show homogeneousComponent j p = 0 from hh.weightedHomogeneousComponent_ne j he]
  exact Submodule.zero_mem _

/-- The power-sum spaces from Appendix F cover every symmetric polynomial. -/
theorem sym_component (p : Sym a) (d : ℕ) :
    homogeneousComponent d p.val ∈ space a d := by
  obtain ⟨f,rfl⟩ := (symmetricEquiv a).surjective p
  have he : (symmetricEquiv a f).val = putElem a f := by
    change (esymmAlgHom (Fin a) ℝ a f).val = _
    rw [esymmAlgHom_apply]
    rfl
  rw [he,as_sum f,map_sum,map_sum]
  apply Submodule.sum_mem
  intro e _
  rw [putElem,aeval_monomial,Finsupp.prod_fintype _ _ (by simp),
    algebraMap_eq, ← smul_eq_C_mul]
  apply space_component
  exact Submodule.smul_mem _ _ (space_prod _ _ (fun i : Fin a => (i.val+1)*e i)
    (fun _ _ => space_pow (elem_mem _ _) _))

theorem delta_component (p : P a) (m d : ℕ) :
    delta a ^ m * homogeneousComponent d p =
      homogeneousComponent (m*a.choose 2+d) (delta a ^ m * p) := by
  ext e
  rw [coeff_homogeneousComponent,coeff_mul,coeff_mul]
  have hm := delta_homogeneous a m
  split
  · rename_i hd
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    have he : i+j=e := mem_antidiagonal.mp hij
    subst e
    rw [Finsupp.degree_add] at hd
    dsimp only
    by_cases h : coeff i (delta a ^ m) = 0
    · rw [h,zero_mul,zero_mul]
    · have hi : i.degree = m*a.choose 2 := by rw [Finsupp.degree_eq_weight_one]; exact hm h
      rw [coeff_homogeneousComponent,if_pos (by omega)]
  · rename_i hd
    apply sum_eq_zero
    rintro ⟨i,j⟩ hij
    have he : i+j=e := mem_antidiagonal.mp hij
    subst e
    rw [Finsupp.degree_add] at hd
    dsimp only
    by_cases h : coeff i (delta a ^ m) = 0
    · rw [h,zero_mul]
    · have hi : i.degree = m*a.choose 2 := by rw [Finsupp.degree_eq_weight_one]; exact hm h
      rw [coeff_homogeneousComponent,if_neg (by omega),mul_zero]

theorem readout_component {p : P a} (hz : readout a m L p = 0) (d : ℕ) :
    readout a m L (homogeneousComponent d p) = 0 := by
  apply readout_zero.mpr
  intro e he
  rw [delta_component,coeff_homogeneousComponent,readout_zero.mp hz _ he]
  simp

end
end FQHEResearch.LaughlinE05
