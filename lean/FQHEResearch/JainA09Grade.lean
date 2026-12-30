import FQHEResearch.JainA09Rows
import FQHEResearch.JainA05LocalEquality
import FQHEResearch.JainA09Profile

/-! Paper I, §§26–27. Fixed-grade parts of the full row spaces. -/

namespace FQHEResearch.JainA09Grade
open FQHEResearch
open JainA05RankStability.Exterior JainA09MonomialRows JainA09Rows
open JainA05LocalRows JainA05LocalEquality JainA05LocalKernel
open JainA02RelativeIdeal JainA01LocalRieszDirection
open MvPolynomial (homogeneousSubmodule)

variable {p : ℕ}

theorem four_rows (hp : 1 ≤ p) : L4 p = Ugrade 3 p (6*p) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (grade_le hp _ ?_)
  · rintro _ ⟨d,rfl⟩
    apply det_grade
    have he : (∑ i, ordinaryWeight (rows4 d i)) = 4 := by cases d <;> decide
    rw [he,show Nat.choose (3+1) 2 = 6 by decide]
    omega
  · intro b hi h
    rw [show Nat.choose (3+1) 2 = 6 by decide] at h
    rw [show 6*p+(3+1) = 4+p*6 by ring] at h
    obtain ⟨d,hd⟩ := four_used b hi (Nat.add_right_cancel h)
    exact rearrange b _ hi hd _ (Submodule.subset_span ⟨d,rfl⟩)

theorem five_rows (hp : 1 ≤ p) : Ugrade 4 p (10*p+1) ≤ Submodule.span ℂ {det p rows5} := by
  apply grade_le hp
  intro b hi h
  rw [show Nat.choose (4+1) 2 = 10 by decide] at h
  rw [show 10*p+1+(4+1) = 6+p*10 by ring] at h
  exact rearrange b _ hi (five_used b hi (Nat.add_right_cancel h)) _ (Submodule.subset_span (by simp))

theorem six_rows (hp : 1 ≤ p) : L6 p = Ugrade 5 p (sixCut p) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (grade_le hp _ ?_)
  · rintro _ ⟨d,rfl⟩
    apply det_grade
    have he : (∑ i, ordinaryWeight (rows6 d i)) = 9 := by cases d <;> decide
    rw [he,show Nat.choose (5+1) 2 = 15 by decide,sixCut]
    omega
  · intro b hi h
    rw [show Nat.choose (5+1) 2 = 15 by decide,sixCut] at h
    rw [show 15*p+3+(5+1) = 9+p*15 by ring] at h
    obtain ⟨d,hd⟩ := six_used b hi (Nat.add_right_cancel h)
    exact rearrange b _ hi hd _ (Submodule.subset_span ⟨d,rfl⟩)

theorem four_kernel (hp : 1 ≤ p) :
    L4 p = K 3 p ⊓ homogeneousSubmodule (Fin 4) ℂ (6*p) := by
  rw [four_rows hp,Ugrade,U_eq_K 3 p hp (by decide) (by decide)]

theorem five_kernel (hp : 1 ≤ p) {f : P 4} (hf : f ∈ K 4 p)
    (hh : MvPolynomial.IsHomogeneous f (10*p+1)) : ∃ a : ℂ, a • det p rows5 = f :=
  Submodule.mem_span_singleton.mp (five_rows hp ⟨five_le hp hf,hh⟩)

end FQHEResearch.JainA09Grade
