import FQHEResearch.StaticD02Entry

/-! Real-slice polynomial identities determine both independent complex variables. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Polynomial

def line (a b : ℂ) : ℂ[X] := C ((a + star b) / 2) + C ((star b - a) * Complex.I / 2) * X

theorem line_real (a b : ℂ) (t : ℝ) :
    (line b a).eval (t : ℂ) = star ((line a b).eval (t : ℂ)) := by
  simp [line, Complex.star_def]
  ring

theorem line_I (a b : ℂ) : (line a b).eval Complex.I = a := by
  simp only [line, eval_add, eval_mul, eval_C, eval_X]
  rw [div_mul_eq_mul_div, mul_assoc, Complex.I_mul_I]
  ring

theorem independent (F : (Fin n → ℂ) → (Fin n → ℂ) → ℂ)
    (hpoly : ∀ Z Y : Fin n → ℂ[X], ∃ g : ℂ[X], ∀ t : ℂ,
      g.eval t = F (fun i => (Z i).eval t) (fun i => (Y i).eval t))
    (h : ∀ z, F z (fun i => star (z i)) = 0) (z y : Fin n → ℂ) : F z y = 0 := by
  obtain ⟨g,hg⟩ := hpoly (fun i => line (z i) (y i)) (fun i => line (y i) (z i))
  have hzero : g = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t,rfl⟩
    change g.eval (t : ℂ) = 0
    rw [hg]
    have hh : (fun i => (line (y i) (z i)).eval (t : ℂ)) =
        fun i => star ((line (z i) (y i)).eval (t : ℂ)) := funext fun i => line_real _ _ _
    rw [hh, h]
  simpa only [line_I, hzero, eval_zero] using (hg Complex.I).symm

def substitute (Z : Fin n → ℂ[X]) := MvPolynomial.eval₂Hom C Z

theorem eval_substitute (Z : Fin n → ℂ[X]) (t : ℂ) (f : Poly n) :
    (substitute Z f).eval t = MvPolynomial.eval (fun i => (Z i).eval t) f := by
  unfold substitute
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, eval_add, hf, hg, map_add]
  | mul_X f i hf => rw [map_mul, eval_mul, hf, map_mul]; simp

def entryPoly (T : Table n m) (e : Pair n) (Z Y : Fin n → ℂ[X]) (a b : Fin 2) : ℂ[X] :=
  ∑ β : Color n, if β e.val.1 = a ∧ β e.val.2 = b then
    substitute (Z ∘ collapse e) (component T β) *
      (∏ i ∈ spectators e, weight (Y i) (β i)) else 0

theorem eval_entryPoly (T : Table n m) (e : Pair n) (Z Y : Fin n → ℂ[X]) (a b : Fin 2)
    (t : ℂ) :
    (entryPoly T e Z Y a b).eval t =
      entry T e (fun i => (Z i).eval t) (fun i => (Y i).eval t) a b := by
  unfold entryPoly entry
  rw [eval_finset_sum]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs
  · rw [eval_mul, eval_substitute, eval_prod, slice]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    unfold weight
    split_ifs <;> simp
  · exact eval_zero

end
end FQHEResearch.StaticD02
