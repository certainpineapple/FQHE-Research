import FQHEResearch.JainA05RankStabilityWordGrade

/-! Paper I, §11. Higher cross degrees cannot contribute. For
each discarded d, clearing by d+1 is legitimate independently
of the common clearing power chosen for the retained degrees. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA02RelativeIdeal

variable {N q r p d L : ℕ}

noncomputable def constantExp (q L : ℕ) : Exp q := Finsupp.equivFunOnFinite.symm (fun _ => L)

theorem separate_W (e : Split N q r) (L : ℕ) (F : P N) :
    separate e (rename (outIdx e) (W q ^ L) * F) = clear L (separate e F) := by
  have he : separate e (rename (outIdx e) (W q ^ L)) = MvPolynomial.map C (W q ^ L) := by
    rw [separate, rename_rename, show e ∘ outIdx e = Sum.inl by funext i; simp [outIdx]]
    exact DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ℂ _ _) (W q ^ L)
  have hm : MvPolynomial.map (C : ℂ →+* P r) (W q ^ L) = monomial (constantExp q L) 1 := by
    rw [W, map_pow, map_prod, ← Finset.prod_pow, ← prod_X_pow_eq_monomial]
    simp only [MvPolynomial.map_X]
    symm
    calc
      _ = ∏ i, (X i : Nested q r) ^ constantExp q L i := by
        apply Finset.prod_subset (Finset.subset_univ _)
        intro i _ hi
        rw [Finsupp.not_mem_support_iff.mp hi,pow_zero]
      _ = _ := rfl
  have hmul (G H : P N) : separate e (G*H) = separate e G * separate e H := by
    simp only [separate, map_mul]
  rw [hmul,he,hm]
  rfl

theorem coefficient_W (e : Split N q r) (L : ℕ) (F : P N) (a : Exp q) :
    coefficient e (constantExp q L+a) (rename (outIdx e) (W q ^ L) * F) =
      coefficient e a F := by
  change coeff _ (separate e _) = coeff _ (separate e _)
  rw [separate_W,clear,constantExp,coeff_monomial_mul,one_mul]

theorem high_degree_zero (e : Split N q r) (R : Fin (N+1) → Row) (hp : 1 ≤ p)
    (w : Fin (N+1) → ℕ) (hR : ∀ i, RowGrade (R i) (w i)) (t : ℕ)
    (hd : t+(r+1)-p*(r+1).choose 2 < d) (a : Exp q) :
    homogeneousComponent t (coefficient e a (determinant R (degreeInput e p d))) = 0 := by
  rw [← coefficient_W e (d+1), cleared_degree e R hp (by omega : d < d+1), map_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [map_smul,map_smul,map_sum]
  have hz (S : BlockRows (N+1) (r+1)) :
      homogeneousComponent t (detOn (R ∘ inside S) (inWord r p u)) = 0 := by
    by_contra h
    have he := detOn_grade p t u _ (w ∘ inside S) (fun i => hR (inside S i)) h
    rw [degreeWord_composition _ _ hu] at he
    omega
  simp only [map_smul,hz,smul_zero,Finset.sum_const_zero]

theorem truncate (e : Split N q r) (R : Fin (N+1) → Row) (hp : 1 ≤ p)
    (w : Fin (N+1) → ℕ) (hR : ∀ i, RowGrade (R i) (w i)) (t : ℕ)
    (hL : L = t+(r+1)-p*(r+1).choose 2+1) (a : Exp q) :
    (∑ d ∈ (K e p).support, homogeneousComponent t
      (coefficient e a (determinant R (degreeInput e p d)))) =
    ∑ d ∈ Finset.range L, homogeneousComponent t
      (coefficient e a (determinant R (degreeInput e p d))) := by
  let f (d : ℕ) := homogeneousComponent t (coefficient e a (determinant R (degreeInput e p d)))
  let S := (K e p).support
  calc
    _ = ∑ d ∈ S ∩ Finset.range L, f d := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro d hd h
      have hg : L ≤ d := by
        by_contra! he
        exact h (Finset.mem_inter.mpr ⟨hd,Finset.mem_range.mpr he⟩)
      exact high_degree_zero e R hp w hR t (by omega) _
    _ = _ := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro d hd h
      have hz : (K e p).coeff d = 0 := by
        by_contra hne
        exact h (Finset.mem_inter.mpr ⟨Polynomial.mem_support_iff.mpr hne,hd⟩)
      simp only [f,degreeInput,hz,mul_zero,map_zero]

end FQHEResearch.JainA05RankStability.Exterior
