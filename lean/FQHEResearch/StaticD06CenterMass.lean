import FQHEResearch.StaticD06RawCoeff

/-! After the two points coincide, only one transverse oscillator
remains in the matching chart. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four MvPolynomial
noncomputable section

theorem order_injective (e : Edge) {j k a b : ℕ} :
    order e j k = order e a b ↔ j = a ∧ k = b := by
  unfold order
  split <;> simp [and_comm]

theorem order_surjective (e : Edge) (a : Degrees) : ∃ j k, a = order e j k := by
  by_cases h : e.val < 3
  · exact ⟨a.1,a.2,by simp [order,h]⟩
  · exact ⟨a.2,a.1,by simp [order,h]⟩

variable {e : Edge} {M : ℕ} {f : P 4}

theorem centered_support (hc : center e f = f) (M j k : ℕ) (hj : j ≠ 0) :
    coefficient M (chart e) f (order e j k) = 0 := by
  rw [coefficient,basis,pairing_left,← hc,pairing_center]
  let n := count M (chart e,order e j k)
  have h : center e (directed e n j k) = 0 := by
    rw [← directed_mul,map_mul,map_pow,center_line,zero_pow hj,zero_mul]
  change _ * pairing M (center e (directed e n j k)) f = 0
  rw [h,pairing,map_zero,inner_zero_left,zero_div,mul_zero]

theorem centered_parseval (hf : Relative 4 M f) (hc : center e f = f) :
    fockMass M f = ∑ k ∈ Finset.range (M+1),
      (ketWeight (M-k) 0 k : ℝ) * ‖rawCoeff e (M-k) 0 k f‖^2 := by
  let S := (Finset.range (M+1)).image (order e 0)
  have hs : S ⊆ grid M := by
    intro a ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
    rw [mem_grid,order_add,zero_add]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hz (a : Degrees) (ha : a ∈ grid M) (h : a ∉ S) :
      ‖coefficient M (chart e) f a‖^2 = 0 := by
    obtain ⟨j,k,rfl⟩ := order_surjective e a
    have hj : j ≠ 0 := by
      intro he
      rw [mem_grid,order_add] at ha
      exact h (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),by rw [he]⟩)
    rw [centered_support hc M j k hj,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [parseval (chart e) hf,← Finset.sum_subset hs hz]
  unfold S
  rw [Finset.sum_image (by intro j _ k _ h; exact ((order_injective _).mp h).2)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := Finset.mem_range.mp hk
  have ht := rawCoeff_sq e (M-k) 0 k f
  rwa [show k+(M-k)+0 = M by omega] at ht

end
end FQHEResearch.StaticD06
