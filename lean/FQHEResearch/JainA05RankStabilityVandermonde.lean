import FQHEResearch.JainA05RankStabilitySlater

/-! Paper I, §11. Splitting the actual Jastrow factor into two
Vandermondes and the cross factor in an arbitrary particle layout. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA02RelativeIdeal JainA05RowPermutation JainA02PhysicalDelta

variable {m u v N q r : ℕ}

noncomputable def cross (e : Layout m u v) (p : ℕ) : MvPolynomial (Fin m) ℂ :=
  (∏ i : Fin u, ∏ j : Fin v, (X (e.symm (Sum.inl j)) - X (e.symm (Sum.inr i))))^p

private theorem rename_vander (f : Fin u → Fin m) :
    rename f (chargedVandermonde : MvPolynomial (Fin u) ℂ) =
      ∏ i, ∏ j, (if i < j then X (f j)-X (f i) else 1) := by
  simp only [chargedVandermonde, Finset.prod_filter, Fintype.prod_prod_type, map_prod,
    apply_ite, chargedDifference, map_sub, rename_X, map_one]

private theorem block_prod {A : Type*} [CommMonoid A] (H : Fin (u+v) → A) :
    ∏ i, H i = (∏ i : Fin u, H (Fin.castAdd v i)) * (∏ j : Fin v, H (Fin.natAdd u j)) := by
  rw [← Equiv.prod_comp (finSumFinEquiv : Fin u ⊕ Fin v ≃ Fin (u+v)) H,
    Fintype.prod_sum_type]
  rfl

theorem vander_blocks (e : Layout m u v) (h : u+v=m) :
    rename ((front h).trans e.symm) (chargedVandermonde : MvPolynomial (Fin m) ℂ) =
      rename (fun j => e.symm (Sum.inl j)) (chargedVandermonde : MvPolynomial (Fin v) ℂ) *
      rename (fun i => e.symm (Sum.inr i)) (chargedVandermonde : MvPolynomial (Fin u) ℂ) *
      cross e 1 := by
  subst m
  let f := (front (rfl : u+v = u+v)).trans e.symm
  have hi (i : Fin u) : f (Fin.castAdd v i) = e.symm (Sum.inr i) := by
    change e.symm ((Equiv.sumComm _ _) (finSumFinEquiv.symm (Fin.castAdd v i))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  have ho (j : Fin v) : f (Fin.natAdd u j) = e.symm (Sum.inl j) := by
    change e.symm ((Equiv.sumComm _ _) (finSumFinEquiv.symm (Fin.natAdd u j))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  have hii (i j : Fin u) : Fin.castAdd v i < Fin.castAdd v j ↔ i < j := Iff.rfl
  have hoo (i j : Fin v) : Fin.natAdd u i < Fin.natAdd u j ↔ i < j := Nat.add_lt_add_iff_left
  have hio (i : Fin u) (j : Fin v) : Fin.castAdd v i < Fin.natAdd u j := by
    change i.val < u + j.val
    omega
  have hoi (i : Fin u) (j : Fin v) : ¬ Fin.natAdd u j < Fin.castAdd v i := not_lt.mpr (hio i j).le
  rw [rename_vander f, rename_vander, rename_vander, block_prod]
  simp only [block_prod (u:=u) (v:=v), hii, hoo, hio, hoi, hi, ho, if_true, if_false,
    Finset.prod_const_one, one_mul, Finset.prod_mul_distrib, cross, pow_one]
  ring

theorem jastrow_split (e : Split N q r) (p : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ (chargedVandermonde : P N)^p = c •
      (rename (outIdx e) ((chargedVandermonde : P q)^p) *
       rename (inIdx e) ((chargedVandermonde : P r)^p) * cross e p) := by
  let σ := (front (layout_size e)).trans e.symm
  have hv := vander_blocks e (layout_size e)
  have hσ : rename σ (chargedVandermonde : P N) = parity σ • chargedVandermonde := by
    rw [charged_eq_Delta, Delta_rename, parity, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_intCast]
  rw [hσ] at hv
  refine ⟨(parity σ ^ p)⁻¹, inv_ne_zero (pow_ne_zero _ (parity_ne_zero _)), ?_⟩
  have he := congrArg (fun F : P N => F^p) hv
  dsimp only at he
  rw [smul_pow,mul_pow,mul_pow,cross,pow_one] at he
  rw [map_pow,map_pow,cross]
  exact (inv_smul_eq_iff₀ (pow_ne_zero p (parity_ne_zero σ))).mpr he.symm |>.symm

end FQHEResearch.JainA05RankStability.Exterior
