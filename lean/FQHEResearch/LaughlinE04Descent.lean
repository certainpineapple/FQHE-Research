import FQHEResearch.LaughlinE04Substitute

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open Module
variable {b m M r v : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]

theorem assign_dual {ι V : Type} [AddCommGroup V] [Module ℝ V] {x : ι → V}
    (hx : LinearIndependent ℝ x) (y : ι → ℝ) :
    ∃ F : V →ₗ[ℝ] ℝ, ∀ i, F (x i) = y i := by
  let B := Basis.span hx
  obtain ⟨F,hF⟩ := (B.constr ℝ y).exists_extend
  refine ⟨F, fun i => ?_⟩
  calc
    F (x i) = (B.constr ℝ y) (B i) := by
      simpa [B, Basis.span_apply] using DFunLike.congr_fun hF (B i)
    _ = y i := B.constr_basis ℝ y i

/-- A specialization that kills the excess complete functions can be read
using only the orbital window, separately in each homogeneous degree. -/
theorem descend (hb : 0 < b) (hm : m+1 = 2*r) (hM : M = v + r*(b-1))
    {T : P b →ₗ[ℝ] R} (hT : Substitutes T) (hg : ∀ j, v < j → T (g b r j) = 0)
    (F : R →ₗ[ℝ] ℝ) (d : ℕ) :
    ∃ G : Window b m M →ₗ[ℝ] ℝ, ∀ w, wt w = d →
      G (readout b m M (ps b w)) = F (T (ps b w)) := by
  obtain ⟨G,hG⟩ := assign_dual (vector_independent (d := d) hb hm hM)
    (fun t => F (T (gRow b r (rows t))))
  let D := G.comp (readout b m M).toLinearMap - F.comp T
  have hz (e : Fin b → ℕ) (he : ∑ i, e i = d) : D (gRow b r e) = 0 := by
    change G (readout b m M (gRow b r e)) - F (T (gRow b r e)) = 0
    apply sub_eq_zero.mpr
    by_cases h : ∀ i, e i ≤ v
    · obtain ⟨t,σ,hσ⟩ := sort_rows e h he
      have h' := hG t
      simp only [vector, hσ, gRow, Function.comp_apply] at h'
      rw [Equiv.prod_comp σ (fun i => g b r (e i))] at h'
      exact h'
    · push_neg at h
      obtain ⟨i,hi⟩ := h
      rw [gRow, map_prod, prod_eq_zero (mem_univ i) (cutoff hb hm (by omega)), map_zero,
        hT.prod _ _ (fun _ => space_symm (g_mem _ _ _)),
        prod_eq_zero (mem_univ i) (hg _ hi), map_zero]
  refine ⟨G, fun w hw => ?_⟩
  exact sub_eq_zero.mp (annihilate_ps D (by omega : 0 < r) hz w hw)

end FQHEResearch.LaughlinE04
