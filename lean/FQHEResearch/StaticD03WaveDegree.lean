import FQHEResearch.StaticD03WordWave

/-! Physical angular degree in the two-level coordinate system. -/

namespace FQHEResearch.StaticD03.Chart
open MvPolynomial Plane
noncomputable section

variable {s d : ℕ} {ι : Type} [Fintype ι]

def Weight (d : ℕ) (u : Word s) :=
  (∑ i, (u i).2) = d + bars (fun i => (u i).1)

theorem weight_perm {u : Word s} (hu : Weight d u) (σ : Equiv.Perm (Fin s)) :
    Weight d (u ∘ σ) := by
  exact (Equiv.sum_comp σ (fun i => (u i).2)).trans (hu.trans
    (congrArg (d + ·) (Equiv.sum_comp σ (fun i => if (u i).1 then (1:ℕ) else 0)).symm))

theorem top_degree (o : Orb) (b : Bool) (h : c o b ≠ 0) :
    top o b + (if o.1 then 1 else 0) = o.2 + (if b then 1 else 0) := by
  obtain ⟨a,r⟩ := o
  cases a <;> cases b <;> simp [top, powers, c, coeff, side] at h ⊢
  omega

theorem homogeneous_product {u : Word s} (hu : Weight d u) (b : Pattern s) :
    (productWave u b).IsHomogeneous (d + bars b) := by
  by_cases hc : ∀ i, c (u i) (b i) ≠ 0
  · have he := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin s)) = _)
      (fun i _ => top_degree (u i) (b i) (hc i))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hu] at he
    have hd : (∑ i, top (u i) (b i)) = d + bars b := by
      change (∑ i, top (u i) (b i)) + bars (fun i => (u i).1) =
        (d + bars (fun i => (u i).1)) + bars b at he
      omega
    rw [← hd]
    refine IsHomogeneous.prod _ _ _ fun i _ => ?_
    simpa only [zero_add, one_mul] using
      (isHomogeneous_C (Fin s) (c (u i) (b i) : ℂ)).mul
        ((isHomogeneous_X ℂ i).pow (top (u i) (b i)))
  · push_neg at hc
    obtain ⟨i, hi⟩ := hc
    have hz : productWave u b = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [atom, hi])
    rw [hz]
    exact isHomogeneous_zero _ _ _

theorem wave_degree (p : ℕ) (u : ι → Word s) (hu : ∀ i, Weight d (u i)) (x : ι → ℝ) :
    Degree d (wave p u x) := by
  intro b
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa only [zero_add] using
    (isHomogeneous_C (Fin s) (signed s p x i : ℂ)).mul
      (homogeneous_product (weight_perm (hu i.1) i.2) b)

end
end FQHEResearch.StaticD03.Chart