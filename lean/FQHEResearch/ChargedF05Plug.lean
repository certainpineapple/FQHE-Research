import FQHEResearch.ChargedF05Program

/-! Division in a free coordinate by a moving monic linear factor.
The quotient of a regular family remains regular. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n k j : ℕ} {ι : Type*} {A : Subalgebra ℂ (ι → ℂ)}

def plug (i : Fin n) (w : ℂ) : V n →ₐ[ℂ] V n :=
  aeval (fun l => if l = i then C w else X l)

theorem plug_X (i l : Fin n) (w : ℂ) :
    plug i w (X l) = if l = i then C w else X l := by simp [plug]

theorem plug_sym {f : V (n+1)} (hf : Sym f) (w : ℂ) (hz : pin n w f = 0)
    (i : Fin (n+1)) : plug i w f = 0 := by
  let σ := Equiv.swap 0 i
  have h (g : V (n+1)) :
      plug i w (rename σ g) = rename (σ ∘ Fin.succ) (pin n w g) := by
    induction g using MvPolynomial.induction_on with
    | C a => simp [pin,chargedResidueHeadSpecialize_C,plug]
    | add f g h e => simp [map_add,h,e]
    | mul_X g l h =>
      rw [map_mul,map_mul,map_mul,map_mul,h,rename_X,plug_X]
      cases l using Fin.cases with
      | zero => simp [σ,pin,chargedResidueHeadSpecialize_X_zero]
      | succ l =>
        have hne : σ l.succ ≠ i := by
          rw [← show σ 0 = i from Equiv.swap_apply_left _ _]
          exact σ.injective.ne (Fin.succ_ne_zero _)
        simp [hne,pin,chargedResidueHeadSpecialize_X_succ]
  simpa only [hf σ,hz,map_zero] using h f

theorem Family.remainder (i : Fin n) {w : ι → ℂ} (hw : w ∈ A) {f : ι → V n}
    (hf : Family A f) :
    ∃ g : ι → V n, Family A g ∧
      ∀ t, f t - plug i (w t) (f t) = (X i - C (w t)) * g t := by
  induction hf with
  | const f =>
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨_,.const 0,by simp [plug]⟩
    | add f g h e =>
      obtain ⟨u,hu,eu⟩ := h
      obtain ⟨v,hv,ev⟩ := e
      refine ⟨_,hu.add hv,fun t => ?_⟩
      rw [map_add,mul_add,← eu,← ev]; ring
    | mul_X f l h =>
      obtain ⟨u,hu,eu⟩ := h
      by_cases he : l = i
      · subst l
        have hw' : Family A (fun t => (C (w t) : V n)) := by
          simpa only [smul_eq_C_mul,mul_one] using Family.scale hw (Family.const (1 : V n))
        refine ⟨_,(Family.const f).add (hu.mul hw'),fun t => ?_⟩
        rw [map_mul,plug_X,if_pos rfl,mul_add,← mul_assoc _ (u t),← eu]
        ring
      · refine ⟨_,hu.mul (.const (X l)),fun t => ?_⟩
        rw [map_mul,plug_X,if_neg he,← mul_assoc,← eu,sub_mul]
  | add _ _ h e =>
    obtain ⟨u,hu,eu⟩ := h
    obtain ⟨v,hv,ev⟩ := e
    refine ⟨_,hu.add hv,fun t => ?_⟩
    rw [map_add,mul_add,← eu,← ev]; ring
  | scale ha _ h =>
    obtain ⟨u,hu,eu⟩ := h
    refine ⟨_,Family.scale ha hu,fun t => ?_⟩
    rw [map_smul,← smul_sub,eu,mul_smul_comm]

end FQHEResearch.OrbitalWindow.Mark
