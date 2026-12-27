import FQHEResearch.LaughlinE04Basis

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial

variable {b : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]

/-- Only the restriction to the symmetric subalgebra is multiplicative. -/
structure Substitutes (T : P b →ₗ[ℝ] R) : Prop where
  unit : T 1 = 1
  mul : ∀ p q : P b, p.IsSymmetric → q.IsSymmetric → T (p*q) = T p * T q

theorem substitution_exists (z : Fin b → R) :
    ∃ T : P b →ₗ[ℝ] R, Substitutes T ∧ ∀ j : Fin b, T (elem b (j.val+1)) = z j := by
  let S := symmetricSubalgebra (Fin b) ℝ
  let E : P b ≃ₐ[ℝ] S := esymmAlgEquiv ℝ (Fintype.card_fin b)
  let H := (aeval z).comp E.symm.toAlgHom
  obtain ⟨T,hT⟩ := LinearMap.exists_extend (p := S.toSubmodule) H.toLinearMap
  have h (p : S) : T p.val = H p := DFunLike.congr_fun hT p
  refine ⟨T, ⟨(h 1).trans (map_one H), ?_⟩, ?_⟩
  · intro p q hp hq
    let x : S := ⟨p,hp⟩
    let y : S := ⟨q,hq⟩
    exact (h (x*y)).trans (by rw [map_mul, ← h, ← h])
  · intro j
    have he : (E (X j)).val = elem b (j.val+1) := by
      change (esymmAlgHom (Fin b) ℝ b (X j)).val = _
      rw [esymmAlgHom_apply, aeval_X]
      rfl
    rw [← he, h]
    change aeval z (E.symm (E (X j))) = z j
    rw [E.symm_apply_apply, aeval_X]

lemma ps_symm (n : ℕ) (w) : (ps n w).IsSymmetric := by
  induction w with
  | nil => exact IsSymmetric.one
  | cons k w ih =>
    unfold ps pw
    rw [word_cons]
    exact (psum_isSymmetric (Fin n) ℝ (k+1)).mul ih

lemma space_symm {d : ℕ} {p : P b} (hp : p ∈ space b d) : p.IsSymmetric := by
  have h : space b d ≤ (symmetricSubalgebra (Fin b) ℝ).toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,_,rfl⟩
    exact ps_symm b w
  exact h hp

variable {T : P b →ₗ[ℝ] R}

lemma Substitutes.map_ps (hT : Substitutes T) (w) :
    T (ps b w) = word (fun k => T (powers X k)) w := by
  induction w with
  | nil => exact hT.unit
  | cons k w ih =>
    change T (powers X k * ps b w) = _
    rw [hT.mul (powers X k) _ (psum_isSymmetric (Fin b) ℝ (k+1)) (ps_symm b w), ih, word_cons]

lemma Substitutes.prod (hT : Substitutes T) {ι : Type} (s : Finset ι)
    (p : ι → P b) (h : ∀ i, (p i).IsSymmetric) :
    T (∏ i ∈ s, p i) = ∏ i ∈ s, T (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hT.unit
  | @insert i s hi ih =>
    have hs : (∏ j ∈ s, p j).IsSymmetric := by
      intro σ
      rw [map_prod]
      exact prod_congr rfl fun j _ => h j σ
    rw [prod_insert hi, prod_insert hi, hT.mul _ _ (h i) hs, ih]

end FQHEResearch.LaughlinE04
