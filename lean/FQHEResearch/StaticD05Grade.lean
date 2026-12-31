import FQHEResearch.StaticD05Relative

/-! Restore both the relative-coordinate and homogeneous restrictions
after polynomial gluing. Both projections preserve each pair ideal. -/

namespace FQHEResearch.StaticD05
open MvPolynomial StaticD03.Plane
noncomputable section

variable {n d k : ℕ} {f g : P n}

theorem component_mul (hf : f.IsHomogeneous k) (g : P n) (d : ℕ) :
    homogeneousComponent d (f*g) =
      if k ≤ d then f * homogeneousComponent (d-k) g else 0 := by
  have he : homogeneousComponent d (f*g) =
      ∑ t ∈ Finset.range (g.totalDegree+1),
        homogeneousComponent d (f * homogeneousComponent t g) := by
    rw [← map_sum,← Finset.mul_sum,sum_homogeneousComponent]
  have ht (t) : homogeneousComponent d (f * homogeneousComponent t g) =
      if d = k+t then f * homogeneousComponent t g else 0 :=
    homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous t g))
  simp_rw [ht] at he
  rw [he]
  split_ifs with hk
  · rw [Finset.sum_eq_single (d-k),if_pos (by omega)]
    · intro t _ ht'
      exact if_neg (by omega)
    · intro h
      have hm : g.totalDegree < d-k := by simp at h; omega
      rw [homogeneousComponent_eq_zero _ _ hm,mul_zero,ite_self]
  · exact Finset.sum_eq_zero fun t _ => if_neg (by omega)

def centerAt (a : Fin n) : P n →+* P n := eval₂Hom C fun i => X i - X a

theorem center_fixed (a : Fin n) (hf : Relative n d f) : centerAt a f = f := by
  induction hf with
  | const c => simp [centerAt,eval₂Hom_C]
  | zero => rw [map_zero]
  | add _ _ h g => rw [map_add,h,g]
  | step i j _ h =>
    rw [map_mul,map_sub,h]
    simp [centerAt,eval₂Hom_X']

theorem center_relative (a : Fin n) (f : P n) (d : ℕ) :
    Relative n d (homogeneousComponent d (centerAt a f)) := by
  induction f using MvPolynomial.induction_on generalizing d with
  | C c =>
    rw [centerAt,eval₂Hom_C,homogeneousComponent_of_mem (isHomogeneous_C _ _)]
    split_ifs with h
    · subst d; exact .const _
    · exact .zero _
  | add f g h k => rw [map_add,map_add]; exact (h d).add (k d)
  | mul_X f i h =>
    have hi : centerAt a (X i) = X i - X a := by simp [centerAt,eval₂Hom_X']
    rw [map_mul,hi,mul_comm,component_mul ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ a))]
    split_ifs with hd
    · simpa only [Nat.sub_add_cancel hd] using (h (d-1)).step a i
    · exact .zero _

theorem project_congr (a : Fin n) (hf : Relative n d f) (hg : Relative n k g)
    {x : P n} (h : g ∣ f - x) : g ∣ f - homogeneousComponent d (centerAt a x) := by
  have hm := map_dvd (centerAt a) h
  rw [map_sub,center_fixed a hf,center_fixed a hg] at hm
  obtain ⟨q,hq⟩ := hm
  have hc := congrArg (homogeneousComponent d) hq
  rw [map_sub, homogeneousComponent_of_mem hf.grade,if_pos rfl,component_mul hg.grade] at hc
  rw [hc]
  split_ifs
  · exact dvd_mul_right _ _
  · exact dvd_zero _

end
end FQHEResearch.StaticD05
