import FQHEResearch.LaughlinE03Sylvester
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Invertibility of the Sylvester matrix gives the Bézout identity
needed to glue the two orbital functionals. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]

theorem res_map {S : Type*} [CommRing S] (φ : R →+* S) (n d : ℕ) (U V : Polynomial R) :
    φ (res n d U V) = res n d (U.map φ) (V.map φ) := by
  rw [res, RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change φ ((syl d U V i.val).coeff j.val) =
    (syl d (U.map φ) (V.map φ) i.val).coeff j.val
  rw [← coeff_map]
  simp [syl, apply_ite]

theorem res_unit {d : ℕ} {U V : Polynomial (PowerSeries R)}
    (h : Full d U) (hv : V.map (PowerSeries.constantCoeff R) = 1) (n : ℕ) :
    IsUnit (res n d U V) := by
  have he : Full d (U.map (PowerSeries.constantCoeff R)) :=
    ⟨natDegree_map_le.trans h.deg, by rw [coeff_map, h.lead, map_one]⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, res_map, hv, res_one _ he]
  exact isUnit_one

theorem res_coprime {n d e : ℕ} {U V : Polynomial R} (hn : 0 < n)
    (h : Full d U) (hv : V.natDegree ≤ e) (he : d+e ≤ n)
    (hu : IsUnit (res n d U V)) : IsCoprime U V := by
  let M := rows n (syl d U V)
  let r : Fin n := ⟨0,hn⟩
  have heq : ∑ i : Fin n, C (M⁻¹ r i) * syl d U V i.val = 1 := by
    ext j
    rw [finset_sum_coeff]
    simp only [coeff_C_mul]
    by_cases hj : j < n
    · let k : Fin n := ⟨j,hj⟩
      have hM := congrArg (fun A : Matrix (Fin n) (Fin n) R => A r k)
        (Matrix.nonsing_inv_mul M hu)
      dsimp only at hM
      rw [Matrix.mul_apply, Matrix.one_apply] at hM
      simp only [coeff_one, show j = 0 ↔ r = k from ⟨fun h => Fin.ext h.symm, fun h =>
        (congrArg Fin.val h).symm⟩]
      exact hM
    · have hz (i : Fin n) : (syl d U V i.val).coeff j = 0 :=
        coeff_eq_zero_of_natDegree_lt ((syl_bound h hv he i.isLt).trans_le (le_of_not_gt hj))
      simp [hz, coeff_one, show j ≠ 0 by omega]
  let J := Ideal.span ({U} : Set (Polynomial R)) ⊔ Ideal.span {V}
  have hmem : (1 : Polynomial R) ∈ J := by
    rw [← heq]
    apply Submodule.sum_mem
    intro i _
    apply Ideal.mul_mem_left
    unfold syl
    split
    · exact Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨_,rfl⟩)
    · exact Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨_,rfl⟩)
  obtain ⟨p,hp,q,hq,hpq⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨x,rfl⟩ := Ideal.mem_span_singleton'.mp hp
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hq
  exact ⟨x,y,hpq⟩

end FQHEResearch.LaughlinE03