import FQHEResearch.StaticD03Leading

/-! Spectator inversion for unsorted, labelled products with repetitions.
Every coefficient is the sum over its distinct occurrences. -/

namespace FQHEResearch.StaticD03.Chart
open Plane MvPolynomial
noncomputable section

variable {s : ℕ} {ι : Type} [Fintype ι]

theorem superpose_collect (u : ι → Word s) (x : ι → ℝ) (b : Pattern s) :
    superpose u x b =
      ∑ v ∈ Finset.univ.image u, scalar (collect u x v) * productWave v b := by
  simp only [superpose, collect, map_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (u i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]

theorem superpose_kernel (u : ι → Word s) (x : ι → ℝ)
    (hz : superpose u x = 0) (w : Word s) : collect u x w = 0 := by
  by_contra hw
  let T := Finset.univ.image u
  let S := T.filter (fun v => collect u x v ≠ 0)
  have hT : w ∈ T := by
    by_contra h
    apply hw
    exact Finset.sum_eq_zero fun i hi => if_neg fun he => h (Finset.mem_image.mpr ⟨i,hi,he⟩)
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image S (fun v => bars (profile v))
    ⟨w,Finset.mem_filter.mpr ⟨hT,hw⟩⟩
  obtain ⟨hv', hn⟩ := Finset.mem_filter.mp hv
  have H := superpose_collect u x (profile v)
  rw [hz, Pi.zero_apply] at H
  have HE := congrArg (MvPolynomial.coeff (powersOf v)) H
  rw [coeff_zero, coeff_sum, Finset.sum_eq_single_of_mem v hv'] at HE
  · simp [scalar, coeff_C_mul, leading_product] at HE
    exact hn (Complex.ofReal_eq_zero.mp HE.symm)
  · intro y hy hne
    by_cases he : collect u x y = 0
    · simp [he]
    have hle := hm y (Finset.mem_filter.mpr ⟨hy,he⟩)
    simp [scalar, coeff_C_mul, leading_coeff y v hle, hne]

end
end FQHEResearch.StaticD03.Chart