import FQHEResearch.StaticD06Spin

/-! Restricting an ordered two-particle contact to the allowed local
character. The center one-quantum channel has the opposite parity. -/

namespace FQHEResearch.StaticD06
noncomputable section

theorem jetFactor_allowed {p j : ℕ} (hp : j < p) (hj : j%2 = (p-1)%2) :
    jetFactor p (j+2) =
      ![(4:ℝ)^j, if j+2 < p then 4^(j+1) else 0,
        (if j+2 < p then 4^(j+2)/2 else 0) + (if j+4 < p then 4^(j+2) else 0),0] := by
  have hh : (j+2)%2 = (p-1)%2 := by omega
  simp [jetFactor,hh,hp,show 1 ≤ j+2 by omega,show 2 ≤ j+2 by omega]

theorem spin_complex {p j : ℕ} (hj : j%2 = (p-1)%2) (x : Spinor) :
    spinEnergy p (j+2) x = (oscillatorWeight 1 j : ℝ) *
      jetComplex p j (compress x) := by
  rcases lt_or_ge j p with h|h
  · rw [jetComplex_formula h,spinEnergy,jetFactor_allowed h hj,complexCost]
    have h₀ : transform (j+2) x 0 =
        compress x 0 - (j+1:ℂ) * compress x 1 +
        (j+1:ℂ)*(j+2) * compress x 2 := by
      simp [transform,compress]
      ring
    have h₁ : transform (j+2) x 1 =
        compress x 1 - 2*(j+2:ℂ) * compress x 2 := by
      simp [transform,compress]
    have h₂ : ‖transform (j+2) x 2‖ = ‖compress x 2‖ := by simp [transform,compress]
    rw [show ∀ y : Channel → ℝ, (∑ i, y i) = y 0 + y 1 + y 2 + y 3 from
      fun y => by simp [Fin.sum_univ_succ,add_assoc]]
    rw [h₀,h₁,h₂]
    change (scale p * 4^j * _ + scale p * (if j+2 < p then 4^(j+1) else 0) * _ +
      scale p * ((if j+2 < p then 4^(j+2)/2 else 0) +
      (if j+4 < p then 4^(j+2) else 0)) * _ + scale p * 0 * _) = _
    split_ifs <;> ring
  · rw [spinEnergy_cutoff (by omega : p+2 ≤ j+2),jetComplex,pair_cutoff h,pair_cutoff h]
    ring

theorem spinEnergy_parallelogram (p q : ℕ) (x y : Spinor) :
    spinEnergy p q (x+y) + spinEnergy p q (x-y) =
      2 * spinEnergy p q x + 2 * spinEnergy p q y := by
  simp only [spinEnergy,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : transform q (x+y) i = transform q x i + transform q y i := by
    fin_cases i <;> simp [transform] <;> ring
  have hs : transform q (x-y) i = transform q x i - transform q y i := by
    fin_cases i <;> simp [transform] <;> ring
  rw [ha,hs]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

end
end FQHEResearch.StaticD06
