import FQHEResearch.LaughlinE05PhysicalTriple

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset Equiv
noncomputable section

theorem tupleExp_perm (f : Fin a → Fin (L+1)) (σ : Perm (Fin a)) :
    (tupleExp f).mapDomain σ.symm = tupleExp (f ∘ σ) := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply,Equiv.symm_symm]
  rfl

theorem orbital_perm_tuple (f : Fin a → Fin (L+1)) (σ : Perm (Fin a)) :
    rename σ.symm (orbitalTest L (tupleExp f)) = orbitalTest L (tupleExp (f ∘ σ)) := by
  rw [orbital_permute,tupleExp_perm]

theorem vand_eval (d : Expo 3) :
    eval (fun i => (d i:ℝ)) (delta 3) = vandThree d := by
  rw [delta_three]
  simp [vandThree]

theorem vand_perm (f : Fin 3 → Fin (L+1)) (σ : Perm (Fin 3)) :
    vandThree (tupleExp (f ∘ σ)) = sgn σ * vandThree (tupleExp f) := by
  rw [← vand_eval,← vand_eval]
  have he : (fun i => (tupleExp (f ∘ σ) i:ℝ)) =
      (fun i => (tupleExp f i:ℝ)) ∘ σ := rfl
  rw [he,← eval_rename,delta_rename]
  simp [sgn]

theorem orbital_value_perm (x : State a L) (f : Fin a → Fin (L+1)) (σ : Perm (Fin a)) :
    x.val (orbitalTest L (tupleExp (f ∘ σ))) =
      sgn σ.symm * x.val (orbitalTest L (tupleExp f)) := by
  rw [← orbital_perm_tuple,x.property.1]

theorem vand_noninj (f : Fin 3 → Fin (L+1)) (hf : ¬Function.Injective f) :
    vandThree (tupleExp f) = 0 := by
  unfold vandThree
  by_cases h01 : f 0 = f 1
  · simp [show tupleExp f 0 = tupleExp f 1 from congrArg Fin.val h01]
  by_cases h02 : f 0 = f 2
  · simp [show tupleExp f 0 = tupleExp f 2 from congrArg Fin.val h02]
  by_cases h12 : f 1 = f 2
  · simp [show tupleExp f 1 = tupleExp f 2 from congrArg Fin.val h12]
  exfalso
  apply hf
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all

theorem dual_ite {V : Type} [AddCommGroup V] [Module ℝ V] (p : Prop) [Decidable p]
    (f g : Module.Dual ℝ V) (x : V) : (if p then f else g) x = if p then f x else g x := by
  split <;> rfl

def orderedTriple (L K : ℕ) : Module.Dual ℝ (State 3 L) :=
  ∑ f : Ordered 3 (L+1), if (∑ i, tupleExp f.val i) = K then
    vandThree (tupleExp f.val) • test (orbitalTest L (tupleExp f.val)) else 0

def tripleTerm (L K : ℕ) (x : State 3 L) (f : Fin 3 → Fin (L+1)) : ℝ :=
  if (∑ i, tupleExp f i) = K then vandThree (tupleExp f) *
    x.val (orbitalTest L (tupleExp f)) else 0

theorem tripleOp_ordered (L K : ℕ) : tripleOp L K = orderedTriple L K := by
  classical
  rw [tripleOp_labelled]
  apply LinearMap.ext
  intro x
  let F := tripleTerm L K x
  have hp (σ : Perm (Fin 3)) f : F (f ∘ σ) = F f := by
    have he : (∑ i, tupleExp (f ∘ σ) i) = ∑ i, tupleExp f i := by
      change (∑ i, tupleExp f (σ i)) = _
      exact Equiv.sum_comp σ _
    have hs : sgn σ.symm = sgn σ := by simp [sgn,Perm.sign_symm]
    unfold F tripleTerm
    rw [he,vand_perm,orbital_value_perm,hs]
    split
    · rw [show sgn σ * vandThree (tupleExp f) *
          (sgn σ * x.val (orbitalTest L (tupleExp f))) =
          (sgn σ * sgn σ) * (vandThree (tupleExp f) *
            x.val (orbitalTest L (tupleExp f))) by ring,sgn_sq,one_mul]
    · rfl
  have hz f (hf : ¬Function.Injective f) : F f = 0 := by
    simp [F,tripleTerm,vand_noninj f hf]
  have hh := sum_ordered F hp hz
  have hc : Fintype.card (Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm,Fintype.card_fin]
    decide
  rw [hc] at hh
  have hl : labelledTriple L K x = (1/6:ℝ) * ∑ f, F f := by
    unfold labelledTriple
    rw [LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]
    congr 1
    apply sum_congr rfl
    intro f _
    change (if (∑ i, tupleExp f i) = K then
      vandThree (tupleExp f) • test (orbitalTest L (tupleExp f)) else 0) x = _
    by_cases h : (∑ i, tupleExp f i) = K
    · rw [if_pos h]
      simp only [LinearMap.smul_apply,smul_eq_mul,test_apply,F,tripleTerm,h,if_true]
    · rw [if_neg h]
      simp only [LinearMap.zero_apply,F,tripleTerm,h,if_false]
  have hr : orderedTriple L K x = ∑ f : Ordered 3 (L+1), F f.val := by
    unfold orderedTriple
    rw [LinearMap.sum_apply]
    apply sum_congr rfl
    intro f _
    change (if (∑ i, tupleExp f.val i) = K then
      vandThree (tupleExp f.val) • test (orbitalTest L (tupleExp f.val)) else 0) x = _
    by_cases h : (∑ i, tupleExp f.val i) = K
    · rw [if_pos h]
      simp only [LinearMap.smul_apply,smul_eq_mul,test_apply,F,tripleTerm,h,if_true]
    · rw [if_neg h]
      simp only [LinearMap.zero_apply,F,tripleTerm,h,if_false]
  rw [hl,hr,hh]
  norm_num
  ring

end
end FQHEResearch.LaughlinE05

