import FQHEResearch.StaticD04SlotGrade
import FQHEResearch.StaticD04PurePowerNorm

/-! The exact split of a pure guiding power into distinct occupations.
The norm of the low window is a sum of the squared binomial terms,
not a triangle-inequality surrogate. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {s : ℕ}

private theorem slot_grade_zero (j : Fin s) (k : ℕ) : SlotGrade j k (0 : P s) := by
  intro m hm
  simp at hm

private theorem slot_grade_one (j : Fin s) : SlotGrade j 0 (1 : P s) := by
  change SlotGrade j 0 (monomial 0 (1:ℂ))
  exact slot_grade_monomial _ _ _

theorem slot_grade_pow {j : Fin s} {k : ℕ} {f : P s}
    (hf : SlotGrade j k f) (n : ℕ) : SlotGrade j (n*k) (f^n) := by
  induction n with
  | zero => simpa using slot_grade_one j
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact slot_grade_mul ih hf

private theorem slot_grade_sum {I : Type*} {j : Fin s} {k : ℕ}
    (S : Finset I) (f : I → P s) (h : ∀ i ∈ S, SlotGrade j k (f i)) :
    SlotGrade j k (∑ i ∈ S,f i) := by
  intro m hm
  by_contra hn
  have he := mem_support_iff.mp hm
  apply he
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_contra hne
  exact hn (h i hi m (mem_support_iff.mpr hne))

theorem linear_transverse_slot_grade {j : Fin s} {w : Axis s}
    (hw : w j = 0) : SlotGrade j 0 (linear w) := by
  unfold linear
  apply slot_grade_sum
  intro i hi
  by_cases h : i=j
  · subst i
    simp only [hw,Complex.ofReal_zero,map_zero,zero_mul]
    exact slot_grade_zero j 0
  · have hC : SlotGrade j 0 (C (w i:ℂ)) := by
      change SlotGrade j 0 (monomial 0 (w i:ℂ))
      exact slot_grade_monomial _ _ _
    have hX : SlotGrade j 0 (X i) := by
      rw [X]
      simpa [Finsupp.single_apply,h] using
        (slot_grade_monomial j (Finsupp.single i 1) (1:ℂ))
    simpa only [zero_add] using slot_grade_mul hC hX

theorem slot_window_sum {I : Type*} (j : Fin s) (L : ℕ)
    (S : Finset I) (f : I → P s) :
    slotWindow j L (∑ i ∈ S,f i) = ∑ i ∈ S,slotWindow j L (f i) := by
  ext m
  rw [slot_window_coeff,coeff_sum,coeff_sum]
  by_cases h : m j ≤ L <;> simp [slot_window_coeff,h]

theorem slot_grade_sum_norm_sq (j : Fin s) (S : Finset ℕ) (f : ℕ → P s)
    (h : ∀ k ∈ S, SlotGrade j k (f k)) :
    ‖∑ k ∈ S,f k‖^2 = ∑ k ∈ S,‖f k‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),sum_inner]
  change (∑ i ∈ S, ⟪f i, ∑ k ∈ S, f k⟫_ℂ).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem k hk]
  · exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f k)).symm
  · intro l hl hne
    exact slot_grade_inner_zero (h k hk) (h l hl) hne.symm

end
end FQHEResearch.StaticD04
