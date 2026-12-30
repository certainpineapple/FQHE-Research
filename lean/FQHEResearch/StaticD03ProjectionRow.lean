import FQHEResearch.StaticD03Expansion

/-! The derivative projection in the dimer acts diagonally in the
two-level basis. This identifies all LLL constraints, including the
center-of-mass excitations. -/

namespace FQHEResearch.StaticD03.Chart
open Plane MvPolynomial
noncomputable section

variable {ι : Type} [Fintype ι]

theorem project_word (w : Word 2) :
    project (productWave w) =
      if ∀ j, (w j).1 = false then productWave w (fun _ => false) else 0 := by
  have he : (∀ j, (w j).1 = false) ↔ (w 0).1 = false ∧ (w 1).1 = false := by
    simp [Fin.forall_fin_two]
  simp only [he]
  cases h₀ : (w 0).1 <;> cases h₁ : (w 1).1 <;>
    simp [project, productWave, Fin.prod_univ_two, atom, top, c, scalar, side, powers,
      coeff, h₀, h₁, pderiv_pow, pderiv_C_mul, pderiv_mul]
  ring

theorem project_sum (u : ι → Word 2) (x : ι → ℝ) :
    project (superpose u x) = ∑ r, scalar (x r) * project (productWave (u r)) := by
  simp only [project, superpose, map_sum, scalar, RingHom.comp_apply, pderiv_C_mul,
    mul_add, Finset.sum_add_distrib]

omit [Fintype ι] in
theorem lowest_assign (u : ι → Word 2) (r : Index ι 2) :
    (∀ j, (assign u r j).1 = false) ↔ r.1 ∈ lowest u :=
  ⟨fun h j => by obtain ⟨k,rfl⟩ := r.2.surjective j; exact h k,
    fun h j => h (r.2 j)⟩

omit [Fintype ι] in
theorem product_pure (u : Word 2) (hu : ∀ j, (u j).1 = false) (b : Pattern 2) :
    productWave u b = if b = (fun _ => false) then productWave u (fun _ => false) else 0 := by
  split_ifs with hb
  · rw [hb]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
  have ht : b j = true := Bool.eq_true_of_not_eq_false hj
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp [atom, c, coeff, side, ht, hu]

open Classical in
def mask (u : ι → Word 2) (x : ι → ℝ) (i : ι) := if i ∈ lowest u then x i else 0

theorem project_wave (p : ℕ) (u : ι → Word 2) (x : ι → ℝ) :
    wave p u (mask u x) = Plane.pure (project (wave p u x)) := by
  classical
  funext b
  unfold wave Plane.pure
  rw [project_sum]
  simp only [project_word, superpose]
  by_cases hb : b = fun _ => false
  · subst b
    rw [if_pos rfl]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [if_congr (lowest_assign u r) rfl rfl]
    by_cases he : r.1 ∈ lowest u <;> simp [signed, mask, he]
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases he : r.1 ∈ lowest u
    · rw [product_pure _ ((lowest_assign u r).mpr he), if_neg hb, mul_zero]
    · simp [signed, mask, he]

theorem project_fixed {l : ℕ} {u : ι → Word 2} (hs : Separated l u) (a x : ι → ℝ)
    (ha : wave (l+1) u a = Plane.pure (project (wave (l+1) u x))) :
    x ∈ fixed (lowest u) a := by
  classical
  have h := independent hs ((project_wave (l+1) u x).trans ha.symm)
  intro i hi
  rw [← h]
  exact (if_pos hi).symm

end
end FQHEResearch.StaticD03.Chart