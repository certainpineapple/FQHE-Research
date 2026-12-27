import FQHEResearch.JainA05ProbeIdeal
import FQHEResearch.JainA05LocalOrdersSplit

/-! Paper I, §12. Extending a polynomial operator by the identity
on the spectator variables. Each spectator monomial coefficient
sees the same local matrix. -/

open MvPolynomial
namespace FQHEResearch.JainA05LocalAction
open JainA02RelativeIdeal JainA05RankStability.Exterior JainA05Detector

variable {N u q : ℕ}

abbrev Action (q : ℕ) := P q →ₗ[ℂ] P q

noncomputable def nestedEquiv (e : Split N u q) : P N ≃ₐ[ℂ] Nested u q :=
  (renameEquiv ℂ e).trans (sumAlgEquiv ℂ (Fin (u+1)) (Fin (q+1)))

noncomputable def extend (e : Split N u q) (h : Action q) : Action N :=
  (nestedEquiv e).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap (α:=Exp u) h).comp (nestedEquiv e).toLinearMap)

theorem extend_acts (e : Split N u q) (h : Action q) : ActsOn e h (extend e h) := by
  intro d F
  change coeff d (nestedEquiv e (extend e h F)) = _
  rw [extend,LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,AlgEquiv.apply_symm_apply]
  rfl

theorem acts_unique {e : Split N u q} {h : Action q} {A : Action N}
    (ha : ActsOn e h A) : A = extend e h := by
  apply LinearMap.ext
  intro F
  exact coefficient_ext e _ _ (fun d => (ha d F).trans ((extend_acts e h d F).symm))

theorem coefficient_mul (e : Split N u q) (d : Exp u) (g : P q) (F : P N) :
    coefficient e d (rename (inIdx e) g * F) = g * coefficient e d F := by
  induction F using pure_induction e with
  | hadd F G hF hG => rw [mul_add,map_add,hF,hG,map_add,mul_add]
  | hmul a b =>
    rw [mul_left_comm,← map_mul,coefficient_pure,coefficient_pure,mul_smul_comm]

theorem extend_mul (e : Split N u q) (h : Action q) (g : P u) (F : P N) :
    extend e h (rename (outIdx e) g * F) =
      rename (outIdx e) g * extend e h F := by
  induction F using pure_induction e with
  | hadd F G hF hG => rw [mul_add,map_add,hF,hG,map_add,mul_add]
  | hmul a b =>
    rw [← mul_assoc,← map_mul,(extend_acts e h).pure,(extend_acts e h).pure,
      map_mul,mul_assoc]

def insideSet (e : Split N u q) : Finset (Fin (N+1)) := Finset.univ.image (inIdx e)

@[simp] theorem inside_card (e : Split N u q) : (insideSet e).card = q+1 := by
  rw [insideSet,Finset.card_image_of_injective _ (inIdx_inj e)]
  simp

@[simp] theorem inside_mem (e : Split N u q) (i : Fin (q+1)) :
    inIdx e i ∈ insideSet e := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem extend_outside (e : Split N u q) (h : Action q) {i : Fin (N+1)}
    (hi : i ∉ insideSet e) (F : P N) :
    extend e h (X i * F) = X i * extend e h F := by
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  cases j with
  | inl a => simpa only [rename_X,outIdx] using extend_mul e h (X a) F
  | inr b => exact False.elim (hi (inside_mem e b))

end FQHEResearch.JainA05LocalAction
