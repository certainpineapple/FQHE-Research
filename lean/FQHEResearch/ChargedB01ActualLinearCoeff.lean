import FQHEResearch.ChargedB01SpinorInverseBounds
import FQHEResearch.ChargedB02QPFluxQuadraticDegree

namespace FQHEResearch
open Polynomial JainSpherePhysicalRows
open scoped BigOperators

/-- Actual one-conjugate sphere inner-product coefficients, expanded
over all degree D+1 homogeneous monomials. -/
noncomputable def chargedB01LinearCoeff (D : ℕ) (upper : Bool)
    (H : ℂ[X]) (j : Fin (D+1)) : ℂ :=
  ∑ k : Fin (D+2), H.coeff k.val * basisProjectionCoeff D k.val upper j

theorem chargedB01LinearCoeff_scaled (D : ℕ) (upper : Bool)
    (H : ℂ[X]) (j : Fin (D+1)) :
    ((D:ℂ)+2)*chargedB01LinearCoeff D upper H j =
      (if upper then chargedB01AffineU ((D:ℂ)+1) H else H.derivative).coeff j.val := by
  classical
  unfold chargedB01LinearCoeff
  simp only [Finset.mul_sum]
  have hh (k : Fin (D+2)) :
      ((D:ℂ)+2)*(H.coeff k.val * basisProjectionCoeff D k.val upper j) =
        H.coeff k.val * (if upper then
          (if j.val=k.val then (D:ℂ)+1-(k.val:ℂ) else 0)
          else (if j.val+1=k.val then (k.val:ℂ) else 0)) := by
    have he := actual_row_all_basis D k.val (by omega) upper j
    push_cast at he
    rw [mul_left_comm,he]
    by_cases hu : upper=true <;> by_cases hj : j.val=k.val <;>
      by_cases hj1 : j.val+1=k.val <;> simp [hu,hj,hj1]
  simp_rw [hh]
  cases upper
  · simp only [Bool.false_eq_true,if_false,coeff_derivative]
    let k₀ : Fin (D+2) := ⟨j.val+1,by omega⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀]
    · intro k hk hne
      have he : j.val+1≠k.val := fun h=>hne (Fin.ext h.symm)
      simp [he]
    · simp
  · simp only [if_pos rfl,if_true]
    change _=(chargedQPAffineU ((D:ℂ)+1) H).coeff j.val
    rw [chargedQPAffineU_coeff]
    let k₀ : Fin (D+2) := ⟨j.val,by omega⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀] <;> ring
    · intro k hk hne
      have he : j.val≠k.val := fun h=>hne (Fin.ext h.symm)
      simp [he]
    · simp

noncomputable def chargedB01PhysicalLabelCoeff {I : Type*} (D : ℕ)
    (f g : I→ℂ[X]) (r : I) (k : ℕ) (j : Fin (D+1)) : ℂ :=
  chargedB01LinearCoeff D true (f r*X^k) j+
  chargedB01LinearCoeff D false (g r*X^k) j

theorem chargedB01PhysicalLabelCoeff_scaled {I : Type*}
    (P m : ℕ) (f g : I→ℂ[X]) (r : I) (k : ℕ) (j : Fin (P+m+1)) :
    ((P+m:ℕ):ℂ)+2 ≠ 0 ∧
      (((P+m:ℕ):ℂ)+2)*chargedB01PhysicalLabelCoeff (P+m) f g r k j =
      (chargedB01SpinorA (P:ℂ) (m:ℂ) (f r) (g r)*X^k+
        chargedB01SpinorB (f r) (g r)*(X^k).derivative).coeff j.val := by
  constructor
  · exact_mod_cast (show P+m+2≠0 by omega)
  · unfold chargedB01PhysicalLabelCoeff
    rw [mul_add,chargedB01LinearCoeff_scaled,chargedB01LinearCoeff_scaled]
    simp only [if_pos rfl,if_true, Bool.false_eq_true,if_false,←coeff_add,Nat.cast_add]
    rw [chargedB01SpinorRow_product]

/-- The physical flux cut is automatic for bounded spinor rows, not
an assumed range restriction on the output. -/
theorem chargedB01PhysicalRow_degree (P m k : ℕ) (f g : ℂ[X])
    (hk : k≤P) (h : chargedB01SpinorBounds m f g) :
    (chargedB01SpinorA (P:ℂ) (m:ℂ) f g*X^k+
      chargedB01SpinorB f g*(X^k).derivative).natDegree≤P+m := by
  rw [←chargedB01SpinorRow_product]
  have hb (u : ℂ[X]) (hu : chargedCoeffBound (m+2) u) :
      (u*X^k).natDegree≤P+m+1 := by
    have hdeg := (chargedQP_degree_iff_coeff (m+1) u).2 hu
    apply le_trans natDegree_mul_le
    rw [natDegree_X_pow]
    omega
  have hf := chargedQPAffineU_degree (P+m+1) (f*X^k) (by omega) (hb f h.1)
  have hg := chargedQP_derivative_degree (P+m+1) (g*X^k) (by omega) (hb g h.2)
  change (chargedQPAffineU ((P:ℂ)+(m:ℂ)+1) (f*X^k)+(g*X^k).derivative).natDegree≤P+m
  push_cast at hf
  exact le_trans (natDegree_add_le _ _) (max_le (by omega) (by omega))

end FQHEResearch
