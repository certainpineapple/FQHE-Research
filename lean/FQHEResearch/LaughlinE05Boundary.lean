import FQHEResearch.LaughlinE05PairOps

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

def boundaryWeight (ℓ j : ℕ) : ℝ :=
  weightTwo ℓ 3 j - (ℓ:ℝ)^2 * weightTwo ℓ 1 j

theorem boundary_out (L j : ℕ) (hj : j ≤ L+1) (hl : L < j) :
    boundaryWeight (L+1) j = 0 := by
  have he : j=L+1 := by omega
  subst j
  unfold boundaryWeight weightTwo
  push_cast
  ring

theorem boundary_kills (L : ℕ) (q : Sym 2) :
    pairOp L (L+1) (boundaryWeight (L+1)) (wave L (show 5+1=2*3 by decide) q) = 0 := by
  have ha : Alternates (delta 2 ^ 5 * q.val) :=
    delta_alternates (show 5+1=2*3 by decide) q
  have hh : halfTwo (L+1) (boundaryWeight (L+1)) (delta 2 ^ 5 * q.val) = 0 := by
    have h1 := moment_half (L+1) 1 (Or.inl rfl) ha
    have h3 := moment_half (L+1) 3 (Or.inr rfl) ha
    rw [moment_delta _ _ (Or.inl rfl)] at h1
    rw [moment_delta _ _ (Or.inr rfl)] at h3
    have h1' : halfTwo (L+1) (fun j => (2:ℝ)*j-(L+1)) (delta 2 ^ 5 * q.val) = 0 := by
      simpa [weightTwo] using (mul_eq_zero.mp h1.symm).resolve_left (by norm_num)
    have h3' : halfTwo (L+1) (weightTwo (L+1) 3) (delta 2 ^ 5 * q.val) = 0 :=
      (mul_eq_zero.mp h3.symm).resolve_left (by norm_num)
    have he : halfTwo (L+1) (boundaryWeight (L+1)) (delta 2 ^ 5 * q.val) =
        halfTwo (L+1) (weightTwo (L+1) 3) (delta 2 ^ 5 * q.val) -
        ((L+1:ℕ):ℝ)^2 * halfTwo (L+1) (weightTwo (L+1) 1) (delta 2 ^ 5 * q.val) := by
      unfold halfTwo boundaryWeight
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      by_cases hj : L+1-j < j
      · simp only [if_pos hj]
        ring
      · simp [hj]
    rw [he,h3']
    have : halfTwo (L+1) (weightTwo (L+1) 1) (delta 2 ^ 5 * q.val) = 0 := by
      apply (mul_eq_zero.mp h1.symm).resolve_left (by norm_num)
    rw [this]
    ring
  rw [pairOp_wave L (L+1) _ le_rfl (boundary_out L) q,hh]

end
end FQHEResearch.LaughlinE05
