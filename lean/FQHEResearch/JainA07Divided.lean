import FQHEResearch.JainA07Descendants

/-! Dividing each descendant by the factorial makes its pairing
with a state exactly a coefficient of the common translation. -/

open scoped ComplexConjugate
namespace FQHEResearch.JainA07
open JainA02PhysicalHilbert JainA06

variable {k M : ℕ} (q : Direction k M)

noncomputable def divided (s : ℕ) := (s.factorial:ℂ)⁻¹ • descendant q s

noncomputable def read (x : H k M) (s : ℕ) := @inner ℂ _ _ (divided q s) x

theorem read_descendant (x : H k M) (s : ℕ) :
    read q x s = (s.factorial:ℂ)⁻¹ * @inner ℂ _ _ (descendant q s) x := by
  rw [read,divided,inner_smul_left]
  simp

theorem pass_iff (x : H k M) :
    Pass q x ↔ ∀ s ∈ Finset.range (spin2 q + 1), read q x s = 0 := by
  constructor
  · intro h s _
    rw [read_descendant,h,mul_zero]
  · intro h s
    by_cases hs : s ≤ spin2 q
    · specialize h s (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
      rw [read_descendant] at h
      exact (mul_eq_zero.mp h).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    rw [descendant_zero q (by omega : spin2 q < s),inner_zero_left]

theorem divided_square (s : ℕ) (hs : s ≤ spin2 q) :
    read q (divided q s) s = ((spin2 q).choose s:ℂ) * Z q := by
  rw [read_descendant,divided,inner_smul_right,descendant_square q s hs]
  have hn : (s.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

theorem divided_orthogonal (s r : ℕ) (h : s ≠ r) : read q (divided q r) s = 0 := by
  rw [read_descendant,divided,inner_smul_right,descendant_orthogonal q s r h,mul_zero,mul_zero]

noncomputable def pick (y : H k M) : H k M :=
  ∑ s ∈ Finset.range (spin2 q+1),
    (read q y s / (((spin2 q).choose s:ℂ) * Z q)) • divided q s

theorem pass_pick (y : H k M) : Pass q (y - pick q y) := by
  rw [pass_iff]
  intro s hs
  have hle : s ≤ spin2 q := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  rw [read,inner_sub_right,pick,inner_sum,sub_eq_zero,Finset.sum_eq_single_of_mem s hs]
  · rw [inner_smul_right]
    change read q y s = _ * read q (divided q s) s
    rw [divided_square q s hle]
    by_cases hq : q.v = 0
    · have he : descendant q s = 0 := by
        clear hs hle
        induction s with
        | zero => exact hq
        | succ s ih =>
          change transport (JainA02FluxOperators.lowerFlux Finset.univ) (descendant q s) = 0
          rw [ih,map_zero]
      rw [read_descendant,he,inner_zero_left,mul_zero,zero_div,zero_mul]
    exact (div_mul_cancel₀ _ (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne') (Z_ne q hq))).symm
  · intro r _ hr
    rw [inner_smul_right]
    change _ * read q (divided q r) s = 0
    rw [divided_orthogonal q s r hr.symm,mul_zero]

theorem pick_orthogonal {x : H k M} (hx : Pass q x) (y : H k M) :
    @inner ℂ _ _ x (pick q y) = 0 := by
  rw [pick,inner_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [inner_smul_right,← inner_conj_symm]
  change _ * conj (read q x s) = 0
  rw [(pass_iff q x).mp hx s hs,map_zero,mul_zero]

end FQHEResearch.JainA07