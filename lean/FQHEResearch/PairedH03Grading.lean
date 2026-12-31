import FQHEResearch.PairedH03Weights
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-! Homogeneous substitution into a free algebra on generators of known degrees. -/
noncomputable section
namespace FQHEResearch.PairedH03
open Finset MvPolynomial

abbrev Poly (I : Type) := MvPolynomial I ℂ

variable {I J : Type} [Fintype I] {n m : ℕ} {g : I → Poly J} {w : I → ℕ}

theorem homogeneous_eval (hg : ∀ i, IsHomogeneous (g i) (w i)) (e : I →₀ ℕ) (a : ℂ) :
    IsHomogeneous (aeval g (monomial e a)) (mass w e) := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (by simp)]
  have hi : IsHomogeneous (∏ i, g i ^ e i) (mass w e) := by
    apply IsHomogeneous.prod
    intro i _
    simpa [Nat.mul_comm] using (hg i).pow (e i)
  simpa only [zero_add] using (isHomogeneous_C _ a).mul hi

theorem homog_sum {T : Type} (S : Finset T) (f : T → Poly J)
    (h : ∀ t ∈ S, IsHomogeneous (f t) n) :
    IsHomogeneous (∑ t ∈ S, f t) n :=
  (homogeneousSubmodule J ℂ n).sum_mem h

theorem homog_esymm (k : ℕ) : IsHomogeneous (esymm I ℂ k) k := by
  rw [esymm]
  apply homog_sum
  intro s hs
  simpa [(mem_powersetCard.mp hs).2] using
    IsHomogeneous.prod s (fun i => X i : I → Poly I) (fun _ => 1)
      (fun _ _ => isHomogeneous_X _ _)

variable [DecidableEq I]

def pick (w : I → ℕ) (n : ℕ) (p : Poly I) : Poly I :=
  ∑ e ∈ weights w n, monomial e (coeff e p)

theorem pick_coeff (w : I → ℕ) (n : ℕ) (p : Poly I) (d : I →₀ ℕ) :
    coeff d (pick w n p) = if d ∈ weights w n then coeff d p else 0 := by
  simp [pick,coeff_sum,coeff_monomial]

theorem component_eval (hw : ∀ i, 0 < w i) (hg : ∀ i, IsHomogeneous (g i) (w i))
    (n : ℕ) (p : Poly I) :
    homogeneousComponent n (aeval g p) = aeval g (pick w n p) := by
  have he : pick w n p = ∑ d ∈ p.support,
      if n = mass w d then monomial d (coeff d p) else 0 := by
    ext d
    simp only [pick_coeff,mem_weights hw,coeff_sum]
    simp only [apply_ite (coeff d),coeff_zero,coeff_monomial]
    rw [sum_eq_single d]
    · simp [eq_comm]
    · intro e _ h
      simp [h,h.symm]
    · intro h
      simp [show coeff d p = 0 from not_ne_iff.mp (mt mem_support_iff.mpr h)]
  rw [he,map_sum]
  conv_lhs => rw [p.as_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro d _
  rw [homogeneousComponent_of_mem (n:=mass w d) (homogeneous_eval hg _ _)]
  split <;> simp

end FQHEResearch.PairedH03
