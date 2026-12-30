import FQHEResearch.StaticD03TKJets
import FQHEResearch.StaticD03TKMinima

/-! The TK constant with the matrices expanded into orbital derivatives.
The common factor 2^16 clears the Gaussian moments. The input Slater
determinant 0,1,2 has squared norm 2 and the pair has norm 1. -/

namespace FQHEResearch.StaticD03.TK
noncomputable section

def trimer (x : Fin 19 → ℝ) : ℝ :=
  (∑ i, x i * ∑ j, (threeBare (triple i) (triple j) : ℝ) * x j) / 2^16

def dimer (x : Fin 6 → ℝ) : ℝ :=
  (∑ i, x i * ∑ j, (bare (pair i) (pair j) : ℝ) * x j) / 2^16

theorem trimer_eq (x : Fin 19 → ℝ) : trimer x = quad north x / 4 := by
  simp only [trimer, quad, matrix, north_contact, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    mul_assoc, ← Finset.mul_sum]
  simp only [mul_left_comm _ ((2:ℝ)^14), ← Finset.mul_sum]
  ring

theorem dimer_eq (x : Fin 6 → ℝ) : dimer x = quad south x / 4 := by
  simp only [dimer, quad, matrix, south_contact, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    mul_assoc, ← Finset.mul_sum]
  simp only [mul_left_comm _ ((2:ℝ)^14), ← Finset.mul_sum]
  ring

theorem joint_eq (x : Fin 19 → Fin 6 → ℝ) :
    joint trimer dimer northMass southMass x = combined x / 4 := by
  simp only [joint, combined, trimer_eq, dimer_eq, ← mul_div_assoc,
    ← Finset.sum_div, ← add_div]

private theorem quarter {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {q r : V → ℝ} (h : Form q) (hp : Strict q)
    (he : ∀ x, r x = q x / 4) {S : Set V} (hc : IsClosed S) (hn : S.Nonempty) :
    minimum r S = minimum q S / 4 := by
  obtain ⟨x, hx, hm⟩ := attained h hp hc hn
  rw [minimum_eq hx, he, hm]
  intro y hy
  rw [he, he, ← hm]
  exact div_le_div_of_nonneg_right (minimum_le (fun z _ => h.nonneg z) hy) (by norm_num)

/-- No matrix entries or resolvent values are premised. -/
theorem planar_difference :
    (minimum (joint trimer dimer northMass southMass) (both {0} {0} basis basis) -
      minimum trimer (fixed {0} basis)) / 2 = 54130344250743 / 935358180945625 := by
  rw [quarter combined_form combined_strict joint_eq (both_closed _ _ _ _) (both_nonempty _ _ _ _),
    quarter north_form north_strict trimer_eq (fixed_closed _ _) ⟨basis, fun _ _ => rfl⟩,
    ← tk_exact]
  ring

end
end FQHEResearch.StaticD03.TK