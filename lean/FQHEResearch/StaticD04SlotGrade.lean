import FQHEResearch.StaticD04SlotWindow

/-! Exact orthogonality of unequal occupation exponents in one
coordinate. This is the algebraic binomial-window decomposition. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04 InnerProductSpace ComplexConjugate
noncomputable section

variable {s : ℕ}

def SlotGrade (j : Fin s) (k : ℕ) (f : P s) : Prop :=
  ∀ m ∈ f.support, m j = k

theorem slot_grade_monomial (j : Fin s) (m : Index s) (c : ℂ) :
    SlotGrade j (m j) (monomial m c) := by
  intro d hd
  have he := mem_support_iff.mp hd
  rw [coeff_monomial] at he
  split_ifs at he with h
  · subst d; rfl
  · exact (he rfl).elim

theorem slot_grade_mul {j : Fin s} {a b : ℕ} {f g : P s}
    (hf : SlotGrade j a f) (hg : SlotGrade j b g) : SlotGrade j (a+b) (f*g) := by
  intro m hm
  by_contra hn
  have he := mem_support_iff.mp hm
  apply he
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun e he => ?_
  by_cases hx : coeff e.1 f = 0
  · rw [hx,zero_mul]
  by_cases hy : coeff e.2 g = 0
  · rw [hy,mul_zero]
  exfalso
  apply hn
  have hc := congrArg (fun d : Index s => d j) (Finset.mem_antidiagonal.mp he)
  simp only [Finsupp.add_apply] at hc
  rw [hf _ (mem_support_iff.mpr hx),hg _ (mem_support_iff.mpr hy)] at hc
  exact hc.symm

theorem slot_grade_window_le {j : Fin s} {k L : ℕ} {f : P s}
    (hf : SlotGrade j k f) (h : k ≤ L) : slotWindow j L f = f := by
  ext m
  rw [slot_window_coeff]
  by_cases hm : m ∈ f.support
  · have hh : m j ≤ L := by rw [hf m hm]; exact h
    rw [if_pos hh]
  · rw [not_mem_support_iff.mp hm]
    split_ifs <;> rfl

theorem slot_grade_window_gt {j : Fin s} {k L : ℕ} {f : P s}
    (hf : SlotGrade j k f) (h : L < k) : slotWindow j L f = 0 := by
  ext m
  rw [slot_window_coeff,coeff_zero]
  by_cases hm : m ∈ f.support
  · rw [if_neg (by rw [hf m hm]; omega)]
  · rw [not_mem_support_iff.mp hm]
    split_ifs <;> rfl

theorem slot_grade_inner_zero {j : Fin s} {a b : ℕ} {f g : P s}
    (hf : SlotGrade j a f) (hg : SlotGrade j b g) (hne : a ≠ b) :
    ⟪f,g⟫_ℂ = 0 := by
  rw [inner_eq,pairing]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hng : m ∉ g.support := fun hmg => hne ((hf m hm).symm.trans (hg m hmg))
  rw [not_mem_support_iff.mp hng,mul_zero]

end
end FQHEResearch.StaticD04
