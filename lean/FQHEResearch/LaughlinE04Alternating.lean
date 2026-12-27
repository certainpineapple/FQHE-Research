import FQHEResearch.LaughlinE04Substitute

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial Equiv
variable {n m r d : ℕ}

lemma delta_rename (σ : Perm (Fin n)) :
    rename σ (delta n) = C ((Perm.sign σ : ℤ) : ℝ) * delta n := by
  let V := Matrix.vandermonde (X : Fin n → P n)
  have hv : delta n = V.det := (Matrix.det_vandermonde _).symm
  rw [hv, AlgHom.map_det]
  have he : V.map (rename σ) = V.submatrix σ id := by
    ext i j : 1
    simp [V, Matrix.vandermonde_apply]
  change (V.map (rename σ)).det = _
  rw [he, Matrix.det_permute, map_intCast]

lemma coeff_permute {p : P n} (hp : p.IsSymmetric) (σ : Perm (Fin n)) (e : Expo n) :
    coeff e (delta n ^ m * p) = ((Perm.sign σ : ℤ) : ℝ) ^ m *
      coeff (e.mapDomain σ) (delta n ^ m * p) := by
  rw [← coeff_rename_mapDomain σ σ.injective (delta n ^ m * p), map_mul, hp σ, map_pow,
    delta_rename, mul_pow, ← map_pow, mul_assoc, coeff_C_mul]

theorem distinct_exponents (hm : m+1 = 2*r) {p : P n} (hp : p.IsSymmetric)
    {e : Expo n} (he : coeff e (delta n ^ m * p) ≠ 0) : Function.Injective e := by
  intro i j hij
  by_contra hne
  have hswap : e.mapDomain (swap i j) = e := by
    ext k
    rw [Finsupp.mapDomain_equiv_apply, symm_swap]
    by_cases hi : k = i
    · subst k; simpa using hij.symm
    by_cases hj : k = j
    · subst k; simpa using hij
    rw [swap_apply_of_ne_of_ne hi hj]
  have h := coeff_permute (m := m) hp (swap i j) e
  have hodd : Odd m := ⟨r-1, by omega⟩
  rw [hswap, Perm.sign_swap hne] at h
  change coeff e (delta n ^ m * p) = ((-1 : ℤ) : ℝ) ^ m * coeff e (delta n ^ m * p) at h
  rw [Int.cast_neg, Int.cast_one, hodd.neg_one_pow, neg_one_mul] at h
  apply he
  linarith

lemma ps_homogeneous (n : ℕ) (w : List ℕ) : (ps n w).IsHomogeneous (wt w) := by
  induction w with
  | nil => exact isHomogeneous_one _ _
  | cons k w ih =>
    change (powers X k * ps n w).IsHomogeneous (k+1 + wt w)
    apply IsHomogeneous.mul _ ih
    apply IsHomogeneous.sum
    intro i _
    exact isHomogeneous_X_pow _ _

lemma space_homogeneous {p : P n} (hp : p ∈ space n d) : p.IsHomogeneous d := by
  have h : space n d ≤ homogeneousSubmodule (Fin n) ℝ d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact hw ▸ ps_homogeneous n w
  exact h hp

lemma sum_exponents (e : Expo n) : (∑ i, e i) = Finsupp.weight (1 : Fin n → ℕ) e := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

end FQHEResearch.LaughlinE04
