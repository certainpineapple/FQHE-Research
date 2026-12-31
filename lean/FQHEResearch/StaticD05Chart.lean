import FQHEResearch.StaticD05CenterIdentity
import FQHEResearch.StaticD05Isometry

/-! Gaussian pair chart. The repeated center coordinate has variance
one half, and its adjoint followed by restriction is pair averaging. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane StaticD01 MvPolynomial
open scoped InnerProductSpace
noncomputable section

def halfRoot : ℝ := (Real.sqrt 2)⁻¹

theorem halfRoot_sq : halfRoot^2 = 1/2 := by
  rw [halfRoot,inv_pow,Real.sq_sqrt (by norm_num),one_div]

def chartMatrix (e : Fin 6) : Change := fun k r =>
  if k = (ends e).1 ∨ k = (ends e).2 then
    if (ends e).1 = r then halfRoot else 0
  else if k = r then 1 else 0

def chart (e : Fin 6) := rotate (chartMatrix e)

theorem chart_X (e : Fin 6) (k : Fin 4) :
    chart e (X k) = if k = (ends e).1 ∨ k = (ends e).2 then
      C (halfRoot : ℂ) * X (ends e).1 else X k := by
  by_cases h : k = (ends e).1 ∨ k = (ends e).2 <;>
    simp [chart,coordinate,chartMatrix,h,apply_ite]

theorem chart_common (e : Fin 6) (f : P 4) :
    pderiv (ends e).1 (chart e f) = C (halfRoot : ℂ) * chart e (common e f) := by
  have h (k : Fin 4) : chartMatrix e k (ends e).1 =
      (if k = (ends e).1 then halfRoot else 0) +
      (if k = (ends e).2 then halfRoot else 0) := by
    have hn := distinct e
    unfold chartMatrix
    split_ifs <;> simp_all
  rw [chart,chain_rule]
  simp only [h,Complex.ofReal_add,map_add,add_mul,Finset.sum_add_distrib]
  simp [apply_ite,chart,common_apply,mul_add]

theorem chart_product (e : Fin 6) :
    compose (chartMatrix e) (fun k r => chartMatrix e r k) = average e := by
  funext k r
  have hn := distinct e
  by_cases h : k = (ends e).1 ∨ k = (ends e).2
  · have h' : chartMatrix e r (ends e).1 =
        if r = (ends e).1 ∨ r = (ends e).2 then halfRoot else 0 := by
      unfold chartMatrix; split_ifs <;> simp_all
    unfold compose
    simp only [show ∀ t, chartMatrix e k t = if (ends e).1 = t then halfRoot else 0 from
      fun t => by simp [chartMatrix,h],ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
      if_true,h']
    clear h'
    rcases h with rfl | rfl <;>
      by_cases ha : r = (ends e).1 <;> by_cases hb : r = (ends e).2 <;>
      simp_all [average,flip,← sq,halfRoot_sq,eq_comm]
  · have h' : flip e k = k := Equiv.swap_apply_of_ne_of_ne (not_or.mp h).1 (not_or.mp h).2
    unfold compose
    simp only [show ∀ t, chartMatrix e k t = if k = t then 1 else 0 from
      fun t => by simp [chartMatrix,h],ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,
      if_true,average,h',chartMatrix]
    split_ifs <;> simp_all <;> exact fun hr => by subst_vars; simp_all

end
end FQHEResearch.StaticD05.Four
