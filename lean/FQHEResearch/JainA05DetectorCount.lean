import FQHEResearch.JainA05DetectorSlots

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior

variable {q : ℕ}

noncomputable def count (p : ℕ) : ℂ := if p = 1 then 6 else 2

theorem edge_sum (p : ℕ) :
    (∑ τ : Perm (Fin 3), ((Perm.sign τ : ℤ) : ℂ)^(p-1) * edge p τ) = count p := by
  by_cases hp : p = 1
  · simp [hp,edge,count,Fintype.card_perm,Nat.factorial]
  have h (τ : Perm (Fin 3)) :
      ((Perm.sign τ : ℤ) : ℂ)^(p-1) * edge p τ = if τ 0 = 0 then 1 else 0 := by
    by_cases ht : τ 0 = 0
    · rw [edge,if_pos (Or.inr ht),if_pos ht,← sq,← pow_mul,mul_comm,pow_mul,
        ← Int.cast_pow,← Units.val_pow_eq_pow_val,Int.units_sq,Units.val_one,Int.cast_one,one_pow]
    simp [edge,ht,hp]
  simp_rw [h]
  rw [← Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type]
  simp [count,hp,Fintype.card_perm,Nat.factorial]

theorem weight_sum (p q : ℕ) :
    (∑ σ : Choices q, weight p σ * ∏ i, edge p (σ i)) = (count p)^(q+1) := by
  let f (_ : Fin (q+1)) (τ : Perm (Fin 3)) :=
    ((Perm.sign τ : ℤ) : ℂ)^(p-1) * edge p τ
  have hh := Fintype.prod_sum f
  simp only [f,edge_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_mul_distrib] at hh
  exact hh.symm

theorem no_active (p : ℕ) (σ : Choices q)
    (hσ : (∏ i, edge p (σ i)) ≠ 0) :
    restrictExp (inIdx (split q)) (exponent p σ) = 0 := by
  ext i
  have h := (Finset.prod_ne_zero_iff.mp hσ i (Finset.mem_univ _))
  have h' : p = 1 ∨ σ i 0 = 0 := by
    by_contra hn
    exact h (if_neg hn)
  change exponent p σ (inIdx (split q) i) = 0
  rw [(inside i).1,← (inside i).2,exponent_slot]
  rcases h' with rfl | he
  · simp [order,ell]
  · simp [he,order]

theorem eval_shift (w : Fin (q+1) → ℂ) (F : P q) :
    coeff 0 (shift w F) = eval w F := by
  rw [← constantCoeff_eq]
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF => simp [hF]

end FQHEResearch.JainA05Detector
