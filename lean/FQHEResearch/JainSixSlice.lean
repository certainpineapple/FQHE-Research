import FQHEResearch.JainSixNestedPolynomial
import FQHEResearch.JainLocalRankTransfer

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainSixSlice
open FQHEResearch.JainSixNestedPolynomial
open FQHEResearch.JainSixVandermondeSplit

/-- Extraction of one actual exterior monomial coefficient.
The operation is linear, not a coefficient-ring homomorphism. -/
noncomputable def slice {n : ℕ} (e : Block n false→₀ℕ) (P : Nested n) :
    MvPolynomial (Fin 6) ℝ :=
  ∑ d∈P.support,monomial d (MvPolynomial.coeff e (MvPolynomial.coeff d P))

theorem slice_coeff {n : ℕ} (e : Block n false→₀ℕ) (P : Nested n) (d : Fin 6→₀ℕ) :
    MvPolynomial.coeff d (slice e P)=MvPolynomial.coeff e (MvPolynomial.coeff d P) := by
  classical
  unfold slice
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    simp [hb,Ne.symm hb]
  · intro hd
    have hz : MvPolynomial.coeff d P=0 :=
      not_ne_iff.mp (fun h=>hd (MvPolynomial.mem_support_iff.mpr h))
    simp [hz]

theorem slice_add {n : ℕ} (e : Block n false→₀ℕ) (P Q : Nested n) :
    slice e (P+Q)=slice e P+slice e Q := by
  ext d
  simp only [slice_coeff,MvPolynomial.coeff_add]

theorem slice_inner_mul {n : ℕ} (e : Block n false→₀ℕ)
    (D : MvPolynomial (Fin 6) ℝ) (P : Nested n) :
    slice e (MvPolynomial.map MvPolynomial.C D*P)=D*slice e P := by
  classical
  ext d
  rw [slice_coeff,MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
  simp only [MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [MvPolynomial.coeff_map,MvPolynomial.coeff_C_mul,slice_coeff]

theorem slice_direction {n : ℕ} (e : Block n false→₀ℕ) (A : ExtPoly n)
    (U : MvPolynomial (Fin 6) ℝ) :
    slice e (MvPolynomial.C A*MvPolynomial.map MvPolynomial.C U)=
      MvPolynomial.coeff e A•U := by
  ext d
  rw [slice_coeff,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map]
  rw [mul_comm A (MvPolynomial.C (MvPolynomial.coeff d U)),MvPolynomial.coeff_C_mul]
  simp [MvPolynomial.coeff_smul,mul_comm]

/-- A physical nested polynomial with two local directions
has all actual exterior coefficient slices in their span. -/
theorem slice_rank {n : ℕ} (e : Block n false→₀ℕ)
    (P : Nested n) (A B : ExtPoly n) (U V : MvPolynomial (Fin 6) ℝ)
    (h : P=MvPolynomial.C A*MvPolynomial.map MvPolynomial.C U+
      MvPolynomial.C B*MvPolynomial.map MvPolynomial.C V) :
    slice e P=(MvPolynomial.coeff e A)•U+(MvPolynomial.coeff e B)•V := by
  rw [h,slice_add,slice_direction,slice_direction]

/-- Every genuine slice inherits divisibility by the same inner
factor, with a concrete local quotient obtained by extraction. -/
theorem slice_inner_factor {n : ℕ} (e : Block n false→₀ℕ)
    (H : ExtPoly n) (D : MvPolynomial (Fin 6) ℝ) (Q : Nested n) :
    slice e (MvPolynomial.C H*(MvPolynomial.map MvPolynomial.C D*Q))=
      D*slice e (MvPolynomial.C H*Q) := by
  rw [show MvPolynomial.C H*(MvPolynomial.map MvPolynomial.C D*Q)=
      MvPolynomial.map MvPolynomial.C D*(MvPolynomial.C H*Q) by ring,
      slice_inner_mul]

end FQHEResearch.JainSixSlice
