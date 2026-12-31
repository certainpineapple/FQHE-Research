import FQHEResearch.JainK01Grade
import FQHEResearch.JainA09Slice

/-! Paper II, (II.2). The graded determinant space at the pole.
The coefficient test is on all nonnegative labelled exponents. -/

open MvPolynomial
namespace FQHEResearch.JainK01Allowed
open FQHEResearch
open JainK01Tensor JainK01Rows JainK01Alternant JainK01Grade JainA02RelativeIdeal
open JainA02FluxBasis JainA02PhysicalDelta JainA09Slice

variable {N p t : ℕ}

noncomputable def full (N p : ℕ) : Submodule ℂ (Coeffs N) :=
  Submodule.span ℂ (Set.range (column (N:=N) p))

noncomputable def graded (N p t : ℕ) : Submodule ℂ (Coeffs N) :=
  Submodule.span ℂ {f | ∃ a : Index N → Label,
    Function.Injective a ∧ grade p t a ∧ f = column p a}

noncomputable def D (N p t : ℕ) : Submodule ℂ (P N) :=
  (graded N p t).comap (coordinates N)

noncomputable def takeDegree (t : ℕ) : Coeffs N →ₗ[ℂ] Coeffs N where
  toFun f x := if ∑ i, x i = t then f x else 0
  map_add' _ _ := by funext x; split <;> simp_all
  map_smul' _ _ := by funext x; split <;> simp_all

theorem takeDegree_column (p t : ℕ) (a : Index N → Label) :
    takeDegree t (column p a) ∈ graded N p t := by
  by_cases hz : column p a = 0
  · rw [hz,map_zero]
    exact Submodule.zero_mem _
  by_cases hg : grade p t a
  · have he : takeDegree t (column p a) = column p a := by
      funext x
      change (if ∑ i, x i = t then column p a x else 0) = _
      split
      · rfl
      next h =>
        symm
        by_contra hn
        exact h (Nat.add_right_cancel ((column_grade _ _ hn).trans hg.symm))
    rw [he]
    exact Submodule.subset_span ⟨a,column_inj a hz,hg,rfl⟩
  · have he : takeDegree t (column p a) = 0 := by
      funext x
      change (if ∑ i, x i = t then column p a x else 0) = 0
      split
      next h =>
        by_contra hn
        exact hg (h ▸ column_grade _ _ hn)
      next => rfl
    rw [he]
    exact Submodule.zero_mem _

theorem takeDegree_mem (t : ℕ) {f : Coeffs N} (hf : f ∈ full N p) :
    takeDegree t f ∈ graded N p t := by
  have h : full N p ≤ (graded N p t).comap (takeDegree t) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    exact takeDegree_column p t a
  exact h hf

theorem slice_mem (t : ℕ) {f : P N} (hf : coordinates N f ∈ full N p) :
    slice Finset.univ t f ∈ D N p t := by
  have he : coordinates N (slice Finset.univ t f) = takeDegree t (coordinates N f) := by
    funext x
    exact coeff_slice _ _ _ (exponent x)
  rw [D,Submodule.mem_comap,he]
  exact takeDegree_mem _ hf

theorem graded_support {f : Coeffs N} (hf : f ∈ graded N p t) {x : Exp N}
    (hx : f x ≠ 0) : ∑ i, x i = t := by
  by_contra he
  apply hx
  clear hx
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a,_,ha,rfl⟩ := h
    by_contra hn
    exact he (Nat.add_right_cancel ((column_grade _ _ hn).trans ha.symm))
  | zero => rfl
  | add _ _ _ _ ha hb => rw [Pi.add_apply,ha,hb,add_zero]
  | smul _ _ _ h => rw [Pi.smul_apply,h,smul_zero]

theorem D_bounded (N p t : ℕ) : D N p t ≤ FluxSpace N t := by
  intro f hf i
  apply degreeOf_le_iff.mpr
  intro d hd
  have he : exponent (N:=N) d = d := by ext j; rfl
  have hc : coordinates N f d ≠ 0 := by
    change coeff (exponent (N:=N) d) f ≠ 0
    rw [he]
    exact mem_support_iff.mp hd
  rw [← graded_support (p:=p) (t:=t) hf hc]
  exact Finset.single_le_sum (f:=fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

end FQHEResearch.JainK01Allowed
