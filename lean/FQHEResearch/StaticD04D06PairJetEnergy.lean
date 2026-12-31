import FQHEResearch.StaticD04D06PairJetSources
import FQHEResearch.StaticD04AllOrderRelativeBound

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

theorem pair_constant_norm_sq (z : ℂ) : ‖(C z:P 2)‖^2=‖z‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  change (⟪monomial 0 z,C z⟫_ℂ).re=_
  rw [inner_monomial,coeff_C]
  simp only [mass,Finsupp.zero_apply,Nat.factorial_zero,Nat.cast_one,Finset.prod_const_one,
    Complex.ofReal_one,one_mul,if_pos rfl,if_true]
  change (star z*z).re=‖z‖^2
  rw [mul_comm]
  simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow,Complex.ofReal_re]

theorem pair_read_monomial_sq (a d : ℕ) (c : ℂ) :
    ‖pairCenterRead 0 1 (pairHasseJet 0 1 a (C c*delta^d))‖^2=
      if a=d then (4:ℝ)^d*‖c‖^2 else 0 := by
  rw [pair_center_hasse_delta]
  split_ifs
  · rw [pair_constant_norm_sq,norm_mul,norm_pow,mul_pow]
    norm_num
    rw [← pow_mul,Nat.mul_comm d 2,pow_mul]
    ring
  · simp

theorem d06_pair_jet_energy (d : ℕ) (z : StaticD06.C3) (b : Pattern 2) (a c : ℕ) :
    actualJetEnergy 0 1 (d06PairBasisWave d z) b a c =
      (if a=d ∧ c=0 then (4:ℝ)^d*‖d06GroundCoeff d z‖^2 else 0)+
      (if a=d+1 ∧ c=1 then (4:ℝ)^(d+1)*‖d06AntiCoeff d z‖^2 else 0)+
      (if a=d+2 ∧ c=0 then (1/2:ℝ)*4^(d+2)*‖z 2‖^2 else 0)+
      (if a=d+2 ∧ c=2 then (4:ℝ)^(d+2)*‖z 2‖^2 else 0) := by
  have hne : (0:Fin 2)≠1 := by decide
  obtain ⟨hg,hp,hd,ha⟩ := d06_pair_sources d z b
  have hD : allCenterDouble 0 1 a (d06PairBasisWave d z) b =
      pairHasseJet 0 1 a (pairDouble 0 1 (d06PairBasisWave d z) b) := rfl
  by_cases h0 : c=0
  · subst c
    rw [all_pair_hol_energy hne,allCenterGround_relative hne,allCenterPlus_relative hne,hD,
      hg,hp,hd,pair_read_monomial_sq,pair_read_monomial_sq]
    have hz : pairHasseJet (0:Fin 2) 1 a 0=0 := by simp [pairHasseJet]
    rw [hz,show pairCenterRead (0:Fin 2) 1 0=0 by simp [pairCenterRead]]
    simp only [norm_zero,zero_pow (by decide : 2≠0),mul_zero,add_zero,norm_neg]
    split_ifs <;> simp_all <;> ring
  by_cases h1 : c=1
  · subst c
    rw [all_pair_anti_energy hne,allCenterAnti_relative,ha,pair_read_monomial_sq]
    simp [h0]
  by_cases h2 : c=2
  · subst c
    rw [all_pair_double_anti_energy hne,hD,hd,pair_read_monomial_sq,norm_neg]
    simp
  rw [all_pair_high_anti_energy _ _ _ _ (by omega)]
  simp [h0,h1,h2]

theorem order_select_sum (p a c : ℕ) (v : ℝ) :
    (∑ o : Order p,if ((o.val.1.val+o.val.2.val+1)%2=p%2) then
      (if o.val.1.val=a ∧ o.val.2.val=c then v else 0) else 0) =
      if a+c<p ∧ (a+c+1)%2=p%2 then v else 0 := by
  classical
  by_cases h : a+c<p ∧ (a+c+1)%2=p%2
  · let o : Order p := ⟨(⟨a,by omega⟩,⟨c,by omega⟩),h.1⟩
    rw [if_pos h,Finset.sum_eq_single_of_mem o (Finset.mem_univ _)]
    · simp [o,h.2]
    · intro q _ hq
      by_cases he : q.val.1.val=a ∧ q.val.2.val=c
      · apply False.elim
        apply hq
        apply Subtype.ext
        exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)
      · simp [he]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun o _=>?_
    split_ifs with hpar he
    · exact (h ⟨by rw [← he.1,← he.2]; exact o.prop,by rwa [← he.1,← he.2]⟩).elim
    · rfl
    · rfl

end
end FQHEResearch.StaticD05.ChartBinding
