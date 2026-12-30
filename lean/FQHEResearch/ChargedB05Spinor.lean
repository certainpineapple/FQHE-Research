import FQHEResearch.ChargedB05Compose
import FQHEResearch.ChargedB02QPLowerQuadraticLifts

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Polynomial

/-- A row actually obtained by projecting a degree-(m+2) holomorphic
spinor with two conjugate coordinates. The common normalizing constant
of the sphere integral is restored at determinant level. -/
def Physical (D m : ℕ) (r : SingleQP.Row) : Prop :=
  ∃ F G H : ℂ[X], chargedCoeffBound (m+3) F ∧ chargedCoeffBound (m+3) G ∧
    chargedCoeffBound (m+3) H ∧
    chargedQPSecondPhysicalA ((D+m+2:ℕ):ℂ) F G H = r.1 ∧
    chargedQPSecondPhysicalB ((D+m+2:ℕ):ℂ) F G H = r.2.1 ∧
    chargedB02HighestC F G H = r.2.2

theorem Physical.valid {D m : ℕ} {r : SingleQP.Row} (hr : Physical D m r) :
    SingleQP.Valid D m r := by
  obtain ⟨F,G,H,hF,hG,hH,hA,hB,hC⟩ := hr
  intro k hk
  simpa only [hA,hB,hC] using chargedQPSecondPhysicalRow_degree D m k F G H hk hF hG hH

theorem low_physical {D m : ℕ} {r : Row}
    (hr : r ∈ chargedOriginalRowSpace m (D:ℂ)) : Physical D m (lift r) :=
  chargedQPLowerQuadraticRow_exists D m _ _ hr.1 hr.2.1 hr.2.2

/-- Pure third-level spinor, obtained by contracting the two derivatives
of a homogeneous polynomial of degree m+4 with the conjugate spinor.
Here a is the yet unspecified common normalization. -/
private theorem third_spinor (D m : ℕ) (a : ℂ) (f : ℂ[X]) (hf : f.natDegree ≤ m+4) :
    Physical D m
      (C ((D:ℂ)*(D-1)*a) * f.derivative.derivative,
       C (-2*((D:ℂ)-1)*(m+3)*a) * f.derivative,
       C (((m:ℂ)+4)*(m+3)*a) * f) := by
  obtain ⟨hu,hv,hw⟩ := chargedQPAffineQuadratic_degree (m+4) f (by omega) hf
  have hb (b : ℂ) (g : ℂ[X]) (hg : g.natDegree ≤ m+4-2) :
      chargedCoeffBound (m+3) (C b * g) :=
    (chargedQP_degree_iff_coeff (m+2) _).1
      (le_trans (natDegree_C_mul_le _ _) (by omega))
  refine ⟨_,_,_,hb a _ hw,hb (-2*a) _ hv,hb a _ hu,?_,?_,?_⟩ <;>
    simp only [chargedQPSecondPhysicalA,chargedQPSecondPhysicalB,chargedB02HighestC,
      chargedQPAffineUU_expand,chargedQPAffineUV_expand,chargedQPAffineVV,
      derivative_mul,derivative_X,derivative_X_pow,derivative_C,map_add,map_sub,map_neg,
      Nat.cast_add,map_mul,map_natCast,map_ofNat,map_one,zero_mul,zero_add,mul_zero,add_zero,
      one_mul,mul_one] <;>
    norm_num <;> ring

/-- B.12. The polynomial argument f = X^s gives V_s with leading
coefficient one. Using f directly makes the promotion linear in B. -/
noncomputable def third (D m : ℕ) (f : ℂ[X]) : SingleQP.Row :=
  (C ((D:ℂ)*(D-1)/(((m:ℂ)+4)*(m+3))) * f.derivative.derivative,
   C (-2*((D:ℂ)-1)/(m+4)) * f.derivative, f)

theorem third_physical (D m : ℕ) {f : ℂ[X]} (hf : f.natDegree ≤ m+4) :
    Physical D m (third D m f) := by
  have h₃ : (m:ℂ)+3 ≠ 0 := by exact_mod_cast (by omega : m+3 ≠ 0)
  have h₄ : (m:ℂ)+4 ≠ 0 := by exact_mod_cast (by omega : m+4 ≠ 0)
  have h := third_spinor D m (((m:ℂ)+4)*(m+3))⁻¹ f hf
  rw [mul_inv_cancel₀ (mul_ne_zero h₄ h₃),map_one,one_mul,
      show -2*((D:ℂ)-1)*(m+3)*(((m:ℂ)+4)*(m+3))⁻¹ = -2*((D:ℂ)-1)/(m+4) by
        field_simp; ring,← div_eq_mul_inv] at h
  exact h

end FQHEResearch.Exciton
