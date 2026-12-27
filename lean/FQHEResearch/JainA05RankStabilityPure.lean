import FQHEResearch.JainA05RankStabilitySplit

/-! Paper I, §11. A split-input induction reduces arbitrary
spectator prefactors to separated internal and external factors. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowSweep JainA05RowSpan JainA02RelativeIdeal

variable {q r N : ℕ}

theorem pure_induction (e : Split N q r) (Q : P N → Prop)
    (hadd : ∀ f g, Q f → Q g → Q (f+g))
    (hmul : ∀ (f : P q) (g : P r), Q (rename (outIdx e) f * rename (inIdx e) g))
    (F : P N) : Q F := by
  suffices ∀ (f : P q) (g : P r), Q (F * (rename (outIdx e) f * rename (inIdx e) g)) by
    simpa using this 1 1
  induction F using MvPolynomial.induction_on with
  | C c =>
    intro f g
    have hc := hmul (C c*f) g
    rw [map_mul, rename_C, mul_assoc] at hc
    exact hc
  | add F G hF hG =>
    intro f g
    rw [add_mul]
    exact hadd _ _ (hF _ _) (hG _ _)
  | mul_X F i hF =>
    intro f g
    obtain ⟨b,rfl⟩ := e.symm.surjective i
    cases b with
    | inl j =>
      change Q (F * X (outIdx e j) * _)
      have h := hF (X j*f) g
      rw [map_mul, rename_X, mul_assoc] at h
      rw [mul_assoc]
      exact h
    | inr j =>
      change Q (F * X (inIdx e j) * _)
      rw [mul_assoc, mul_left_comm (X (inIdx e j))]
      have h := hF f (X j*g)
      rw [map_mul, rename_X] at h
      exact h

noncomputable def coefficient (e : Split N q r) (d : Exp q) : P N →ₗ[ℂ] P r where
  toFun F := coeff d (separate e F)
  map_add' F G := by simp only [separate, map_add, coeff_add]
  map_smul' c F := by
    simp only [separate, map_smul, RingHom.id_apply]
    rw [coeff_smul]

theorem coefficient_pure (e : Split N q r) (d : Exp q) (f : P q) (g : P r) :
    coefficient e d (rename (outIdx e) f * rename (inIdx e) g) = coeff d f • g := by
  have h₁ : separate e (rename (outIdx e) f) = MvPolynomial.map C f := by
    rw [separate, rename_rename, show e ∘ outIdx e = Sum.inl by funext i; simp [outIdx]]
    exact DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ℂ _ _) f
  have h₂ : separate e (rename (inIdx e) g) = C g := by
    rw [separate, rename_rename, show e ∘ inIdx e = Sum.inr by funext i; simp [inIdx]]
    exact DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ℂ _ _) g
  have he (a b : P N) : separate e (a*b) = separate e a * separate e b := by
    simp only [separate, map_mul]
  change coeff d (separate e _) = _
  rw [he,h₁,h₂,mul_comm,coeff_C_mul,coeff_map,mul_comm,Algebra.smul_def,
    MvPolynomial.algebraMap_eq]

theorem sweep_coefficient_mem (e : Split N q r) (d : Exp q) (H : P r) (F : P N)
    (R : Fin (N+1) → Row) :
    coefficient e d (sweepRows (F * rename (inIdx e) H) R) ∈ rowSpan H := by
  induction F using pure_induction e with
  | hadd F G hF hG =>
    rw [add_mul, sweepRows_apply, sweep_add, map_add]
    exact Submodule.add_mem _ hF hG
  | hmul f g =>
    rw [mul_assoc, ← map_mul, sweep_split, coefficient_pure]
    exact Submodule.smul_mem _ _ (input_mul_mem _ _ _)

theorem rowSpan_coefficient (e : Split N q r) (d : Exp q) (H : P r) (F : P N)
    (hF : rename (inIdx e) H ∣ F) :
    rowSpan F ≤ (rowSpan H).comap (coefficient e d) := by
  obtain ⟨G,rfl⟩ := hF
  rw [mul_comm]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨R,rfl⟩
  exact sweep_coefficient_mem e d H G R

end FQHEResearch.JainA05RankStability.Exterior
