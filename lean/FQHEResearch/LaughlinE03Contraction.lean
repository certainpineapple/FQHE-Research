import FQHEResearch.LaughlinE03PairSwap

/-! The surviving terms in the doubled permutation sum. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Equiv Equiv.Perm Sum Finset Matrix

variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]

private def pack (p : Perm ι × Perm ι) := Equiv.sumCongr p.2 p.1

omit [DecidableEq ι] [Fintype ι] in
private theorem pack_inj : Function.Injective (pack (ι := ι)) := by
  intro p q he
  apply Prod.ext
  · exact Equiv.ext fun i => Sum.inr.inj (DFunLike.congr_fun he (inr i))
  · exact Equiv.ext fun i => Sum.inl.inj (DFunLike.congr_fun he (inl i))

private theorem pack_of_nonzero {A : ι ⊕ ι → ι ⊕ ι → R}
    (ha : ∀ x i, A x (inl i) = 0) {σ : Perm (ι ⊕ ι)}
    (h : paired (fun _ => A) σ ≠ 0) : ∃ p, pack p = σ := by
  have hr (i : ι) : ∃ j, σ (inr i) = inr j := by
    cases he : σ (inr i) with
    | inl j =>
      apply False.elim
      apply h
      rw [paired, prod_eq_zero (mem_univ i) (by rw [he, ha]), mul_zero]
    | inr j => exact ⟨j,rfl⟩
  choose r hr using hr
  have hi : Function.Injective r := by
    intro i j h
    exact Sum.inr.inj (σ.injective (by rw [hr,hr,h]))
  let e := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hi,rfl⟩)
  have hl (i : ι) : ∃ j, σ (inl i) = inl j := by
    cases he : σ (inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j =>
      obtain ⟨k,hk⟩ := e.surjective j
      exact False.elim (Sum.inl_ne_inr (σ.injective (he.trans
        ((hr k).trans (congrArg inr hk)).symm)))
  choose l hl using hl
  have hj : Function.Injective l := by
    intro i j h
    exact Sum.inl.inj (σ.injective (by rw [hl,hl,h]))
  refine ⟨⟨e, Equiv.ofBijective l ((Fintype.bijective_iff_injective_and_card l).mpr ⟨hj,rfl⟩)⟩, Equiv.ext ?_⟩
  rintro (i|i)
  · exact (hl i).symm
  · exact (hr i).symm

theorem triangular_contraction (A : ι ⊕ ι → ι ⊕ ι → R)
    (ha : ∀ x i, A x (inl i) = 0) :
    contraction A = (Fintype.card (Perm ι) : R) *
      (Matrix.of fun i j => A (inl i) (inr j)).det := by
  let M := Matrix.of fun i j => A (inl i) (inr j)
  have he : contraction A =
      ∑ p : Perm ι × Perm ι, paired (fun _ => A) (pack p) := by
    rw [← sum_image pack_inj.injOn, contraction]
    symm
    apply sum_subset (subset_univ _)
    intro σ _ hs
    by_contra hn
    obtain ⟨p,hp⟩ := pack_of_nonzero ha hn
    exact hs (mem_image.mpr ⟨p,mem_univ _,hp⟩)
  rw [he, Fintype.sum_prod_type]
  have h (τ : Perm ι) : ∑ σ : Perm ι, paired (fun _ => A) (pack (τ,σ)) = M.det := by
    let ε := ((sign τ : ℤ) : R)
    have hε : ε*ε = 1 := by
      unfold ε
      rw [← Int.cast_mul, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one, Int.cast_one]
    calc
      _ = ε * (M.submatrix id τ).det := by
        rw [Matrix.det_apply', Finset.mul_sum]
        apply sum_congr rfl
        intro σ _
        simp [paired, pack, Perm.sign_sumCongr, M, ε, mul_assoc, mul_comm, mul_left_comm]
      _ = M.det := by rw [det_permute', ← mul_assoc, hε, one_mul]
  simp_rw [h]
  rw [sum_const, card_univ, nsmul_eq_mul]

end FQHEResearch.LaughlinE03