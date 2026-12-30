import FQHEResearch.LaughlinE02Minor

/-! The rectangular Schur columns are a basis of the one-sided image.
Detection gives the upper bound, while the Hankel minors give independence. -/

open MvPolynomial Matrix Module
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {a A : ℕ} {d : ℤ}

theorem transition_injective (a A : ℕ) (d : ℤ) :
    Function.Injective (transition a A d).mulVec := by
  classical
  change Function.Injective (transition a A d).mulVecLin
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  intro c hc
  by_contra hn
  let S := Finset.univ.filter (fun p => c p ≠ 0)
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hn
  have hs : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  obtain ⟨q,hq,hm⟩ := Finset.exists_min_image S (fun t => moment (center t)) hs
  have hz := congrFun hc q
  simp only [mulVec, dotProduct, Pi.zero_apply] at hz
  rw [Finset.sum_eq_single q] at hz
  · rw [transition_diagonal] at hz
    exact mul_ne_zero (parity_ne _) (Finset.mem_filter.mp hq).2 hz
  · intro t ht htq
    by_cases hc' : c t = 0
    · rw [hc', mul_zero]
    · rw [transition_off q t (hm _ (Finset.mem_filter.mpr ⟨ht, hc'⟩)) htq.symm, zero_mul]
  · simp

open scoped Classical in
theorem north_unit (a A : ℕ) (d : ℤ) :
    IsUnit (northMatrix a A d * schurWindow a A d) := by
  rw [north_transition, ← mulVec_injective_iff_isUnit]
  intro x y h
  rw [smul_mulVec_assoc, smul_mulVec_assoc] at h
  exact transition_injective a A d (smul_right_injective _ (mult_ne a) h)

open scoped Classical in
def reader (a A : ℕ) (d : ℤ) :=
  (northMatrix a A d * schurWindow a A d)⁻¹ * northMatrix a A d

open scoped Classical in
theorem reader_schur (a A : ℕ) (d : ℤ) :
    reader a A d * schurWindow a A d = 1 := by
  classical
  rw [reader, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (north_unit a A d))]

theorem schur_rank (a A : ℕ) (d : ℤ) :
    (schurWindow a A d).rank = count a (width 2 a A) d := by
  classical
  apply le_antisymm (rank_le_card_width _)
  have h := rank_mul_le_right (reader a A d) (schurWindow a A d)
  rwa [reader_schur, rank_one] at h

theorem window_in_span (A : ℕ) (d : ℤ) (f : P a) (hf : Symmetric f) :
    (fun x : Orb 2 a A d => coeff (idx x.val) (Δ a ^ 2 * f)) ∈
      LinearMap.range (schurWindow a A d).mulVecLin := by
  let G : Option (Label a A d) → P a := fun i => i.elim f schur
  have hG (i) : Symmetric (G i) := by
    cases i with
    | none => exact hf
    | some q => exact schur_symmetric q
  let M := windowMatrix 2 A d G
  have hl : LinearMap.range (schurWindow a A d).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rw [range_mulVecLin, range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨some i, rfl⟩
  have he : M.rank ≤ (schurWindow a A d).rank := by
    rw [schur_rank]
    exact window_rank_le (by decide) A d G hG
  rw [Submodule.eq_of_le_of_finrank_le hl he, range_mulVecLin]
  exact Submodule.subset_span ⟨none,rfl⟩

end FQHEResearch.Laughlin.Boson
