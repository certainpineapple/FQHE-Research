import FQHEResearch.StaticD05PhysicalPairWindow
import FQHEResearch.StaticD05PairShift
import FQHEResearch.StaticD05GaussianFive

/-! Actual repeated-centre evaluation equals setting the relative
slot to zero in the orthonormal pair chart. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
noncomputable section

variable {s : ℕ}

def zeroSlot (j : Fin s) : P s →+* P s :=
  eval₂Hom C (fun k => if k=j then 0 else X k)

@[simp] theorem zero_slot_X (j k : Fin s) :
    zeroSlot j (X k) = if k=j then 0 else X k := eval₂Hom_X' _ _ _

@[simp] theorem zero_slot_C (j : Fin s) (c : ℂ) :
    zeroSlot j (C c) = C c := eval₂Hom_C _ _ _

private theorem zero_slot_monomial_fixed (j : Fin s) (m : Index s) (c : ℂ)
    (hm : m j = 0) : zeroSlot j (monomial m c) = monomial m c := by
  rw [monomial_eq]
  simp only [Finsupp.prod,map_mul,map_prod,map_pow,zero_slot_C,zero_slot_X]
  apply congrArg (fun z => C c*z)
  refine Finset.prod_congr rfl fun k hk => ?_
  have hne : k ≠ j := fun he => (Finsupp.mem_support_iff.mp hk) (he.symm ▸ hm)
  rw [if_neg hne]

theorem zero_slot_eq_window (j : Fin s) (f : P s) :
    zeroSlot j f = slotWindow j 0 f := by
  have hfix : zeroSlot j (slotWindow j 0 f) = slotWindow j 0 f := by
    let g := slotWindow j 0 f
    change zeroSlot j g = g
    calc
      _ = ∑ m ∈ g.support, zeroSlot j (monomial m (coeff m g)) := by
        rw [← map_sum,support_sum_monomial_coeff]
      _ = ∑ m ∈ g.support, monomial m (coeff m g) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ∈ (slotWindow j 0 f).support := hm
        rw [slot_window_support,Finset.mem_filter] at hm'
        exact zero_slot_monomial_fixed _ _ _ (Nat.eq_zero_of_le_zero hm'.2)
      _ = g := support_sum_monomial_coeff g
  obtain ⟨g,hg⟩ := slot_window_tail_dvd j 0 f
  have h := congrArg (zeroSlot j) hg
  simp only [map_sub,map_mul,map_pow,zero_slot_X,if_true,Nat.zero_add,pow_one,zero_mul,hfix] at h
  exact sub_eq_zero.mp h

end
end FQHEResearch.StaticD04

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD01 StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

theorem gaussian_pair_center (i : Fin s) (u : Sample s) :
    gaussian i u i = (pairRoot:ℂ)*Four.sample (u i) := by
  have hn := neg_nonneg.mpr (Real.log_nonpos (u i).1.prop.1 (u i).1.prop.2)
  rw [gaussian,if_pos rfl,Real.sqrt_div hn,pairRoot,Four.sample]
  push_cast
  ring

theorem pair_center_chart_eval {i j : Fin s} (hne : i ≠ j) (u : Sample s) (f : P s) :
    pairCenterEval i j (gaussian i u) f =
      Sector.evaluate u (zeroSlot j (pairChart i j f)) := by
  have he : pairCenterEval i j (gaussian i u) =
      (Sector.evaluate u).comp ((zeroSlot j).comp (pairChart i j)) := by
    apply ringHom_ext
    · intro c; simp [pairCenterEval,Sector.evaluate,pairChart]
    · intro k
      change pairCenterEval i j (gaussian i u) (X k) =
        Sector.evaluate u (zeroSlot j (pairChart i j (X k)))
      by_cases hi : k=i
      · subst k
        rw [pair_chart_Xi,map_mul,map_sub,zero_slot_C,zero_slot_X,zero_slot_X,
          if_neg hne,if_pos rfl,sub_zero,map_mul]
        simp [pairCenterEval,Sector.evaluate,gaussian_pair_center]
      · by_cases hj : k=j
        · subst k
          rw [pair_chart_Xj hne,map_mul,map_add,zero_slot_C,zero_slot_X,zero_slot_X,
            if_neg hne,if_pos rfl,add_zero,map_mul]
          simp [pairCenterEval,Sector.evaluate,gaussian_pair_center]
        · have hc : pairChart i j (X k) = X k := by
            simp [pairChart,pairFrame,hi,hj,linear,pairUnit,apply_ite,ite_mul]
          rw [hc,zero_slot_X,if_neg hj]
          simp [pairCenterEval,Sector.evaluate,gaussian,hi,hj,Four.sample]
  exact DFunLike.congr_fun he f

end
end FQHEResearch.StaticD05
