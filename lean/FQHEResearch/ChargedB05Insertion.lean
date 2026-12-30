import FQHEResearch.ChargedB05Compose

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows JainA05RowProducts Function MvPolynomial
open SingleQP hiding Row

variable {q : ℕ}

noncomputable def z (r : Row) := rightMul Polynomial.X r

noncomputable def pair (R : Fin (q+1) → Row) (i j : Fin (q+1)) :=
  update (update R i (z (R i))) j (z (R j))

theorem full_pair (R : Fin (q+1) → Row) (f : P q) (i j : Fin (q+1)) (hne : i ≠ j) :
    full (lift ∘ pair R i j) f = full (lift ∘ R) (X i * X j * f) := by
  rw [full_lift,full_lift,pair]
  let R' := update R i (z (R i))
  have hr : z (R j) = z (R' j) := by simp [R',hne.symm]
  rw [hr,show z (R' j)=rightMul Polynomial.X (R' j) by rfl,sweep_right]
  unfold z
  rw [sweep_right]
  simp [chargedLiftRow,mul_assoc]

noncomputable def pairDet (p : ℕ) (R : Fin (q+1) → Row) :=
  ∑ i, ∑ j, if i=j then 0 else localDet p (pair R i j)

noncomputable def evaluator (R : Fin (q+1) → Row) : P q →ₗ[ℂ] P q where
  toFun := alt (lift ∘ R)
  map_add' f g := by simp only [alt,map_add,smul_add,Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [alt,map_smul,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _=>smul_comm _ _ _

theorem compose_sum (R : Fin (q+1) → Row) (d : Row) (f : P q) :
    evaluator R (∑ i,localRow d i f) =
      ∑ i, replaceRow (lift ∘ R) i f (compose (R i) d) := by
  change alt _ _ = _
  simp only [replaceRow,LinearMap.coe_mk,AddHom.coe_mk,alt,map_sum,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Fintype.sum_equiv σ
  intro i
  rw [update_comp_perm,σ.symm_apply_apply,Function.comp_assoc]
  exact congrArg _ (full_compose (R ∘ σ) i d f).symm

theorem pair_sum (p : ℕ) (R : Fin (q+1) → Row) :
    evaluator R (∑ i : Fin (q+1),∑ j,if i=j then 0 else X i * X j * chargedVandermonde^p) =
      pairDet p R := by
  change alt _ _ = _
  have aux (i j : Fin (q+1)) :
      (if i=j then 0 else localDet p (pair R i j)) =
      ∑ σ : Equiv.Perm (Fin (q+1)), if i=j then 0 else
        ((Equiv.Perm.sign σ : ℤ):ℂ) •
          full ((lift ∘ pair R i j) ∘ σ) (chargedVandermonde^p) := by
    by_cases h : i=j <;> simp [h,←alt_lift,alt]
  simp only [pairDet,aux,alt,map_sum,Finset.smul_sum]
  conv_rhs =>
    arg 2; ext; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Fintype.sum_equiv σ
  intro i
  apply Fintype.sum_equiv σ
  intro j
  by_cases h : i=j
  · simp [h]
  · rw [if_neg h,if_neg (σ.injective.ne h)]
    have he : pair R (σ i) (σ j) ∘ σ = pair (R ∘ σ) i j := by
      rw [pair,update_comp_perm,update_comp_perm,σ.symm_apply_apply,σ.symm_apply_apply]
      rfl
    rw [Function.comp_assoc,Function.comp_assoc,he,full_pair _ _ _ _ h]

/-- Inserting the cubic vector field on the right of the full
determinant produces precisely the double insertion of z. -/
theorem insertion (p : ℕ) (R : Fin (q+1) → Row) :
    (∑ i, replaceRow (lift ∘ R) i (chargedVandermonde^p) (compose (R i) (S (p*q))))
      + (p/2:ℂ) • pairDet p R = 0 := by
  have he := congrArg (evaluator R) (S_jastrow q p)
  rwa [map_add,map_smul,map_zero,compose_sum,pair_sum] at he

end FQHEResearch.Exciton
