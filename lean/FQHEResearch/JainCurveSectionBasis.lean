import FQHEResearch.JainCuspNormal
import FQHEResearch.JainCuspShiftedPowers

open scoped BigOperators
namespace FQHEResearch.JainCurveSectionBasis
open Polynomial
open FQHEResearch.JainCuspSections
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainCuspShiftedPowers

/-- Literal all-D normalized section with nonzero cusp value
for every n≥3. It is one of the actual physical probes. -/
noncomputable def cuspProbe (n : ℕ) : ℂ[X] :=
  C ((-2:ℂ)^(n-2))*(C (2*(n:ℂ))*X-4)

theorem cuspProbe_zero (n : ℕ) :
    (cuspProbe n).coeff 0= -4*(-2:ℂ)^(n-2) := by
  have h4 : (4:ℂ[X])=C (4:ℂ) := by
    change ((4:ℕ):ℂ[X])=C ((4:ℕ):ℂ)
    exact (map_natCast (C : ℂ→+*ℂ[X]) 4).symm
  rw [cuspProbe,coeff_C_mul,coeff_sub,h4,coeff_C_mul]
  simp [coeff_X,coeff_C] <;> ring

theorem cuspProbe_one (n : ℕ) :
    (cuspProbe n).coeff 1=2*(n:ℂ)*(-2:ℂ)^(n-2) := by
  have h4 : (4:ℂ[X])=C (4:ℂ) := by
    change ((4:ℕ):ℂ[X])=C ((4:ℕ):ℂ)
    exact (map_natCast (C : ℂ→+*ℂ[X]) 4).symm
  rw [cuspProbe,coeff_C_mul,coeff_sub,h4,coeff_C_mul]
  simp [coeff_X,coeff_C] <;> ring

theorem cuspProbe_nonzero (n : ℕ) : (cuspProbe n).coeff 0≠0 := by
  rw [cuspProbe_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

theorem cuspProbe_V (n d : ℕ) (hd : 1≤d) : V n d (cuspProbe n) := by
  constructor
  · unfold cuspProbe
    apply le_trans (natDegree_C_mul_le _ _)
    apply le_trans (natDegree_sub_le _ _)
    apply max_le
    · exact le_trans (natDegree_C_mul_le _ _) (by simpa using hd)
    · simp
  · rw [cuspProbe_zero,cuspProbe_one]
    ring

/-- Exact unique spanning family of V_n from the literal physical
probes: one all-D section plus X² translated powers indexed
0 through d−2. No numerical interpolation. -/
theorem curve_section_reconstruct (n d : ℕ) (hd : 2≤d)
    (f : ℂ[X]) (hf : V n d f) :
    ∃ c : ℂ,∃ a : Fin (d-1)→ℂ,
      f=C c*cuspProbe n+X^2*shiftedPolynomial a := by
  let c := f.coeff 0/(cuspProbe n).coeff 0
  let g := f-C c*cuspProbe n
  have h0 : g.coeff 0=0 := by
    unfold g c
    rw [coeff_sub,coeff_C_mul]
    field_simp [cuspProbe_nonzero n]
    <;> ring
  have h1 : g.coeff 1=0 := by
    have hp := (cuspProbe_V n d (by omega)).2
    have h := hf.2
    have hg : 2*g.coeff 1+(n:ℂ)*g.coeff 0=0 := by
      unfold g
      simp only [coeff_sub,coeff_C_mul]
      linear_combination h-c*hp
    rw [h0,mul_zero,add_zero] at hg
    exact (mul_eq_zero.mp hg).resolve_left (by norm_num)
  obtain ⟨r,hr⟩ := coeff01_dvd_X2 g h0 h1
  have hg : g.natDegree≤d := by
    unfold g
    apply le_trans (natDegree_sub_le _ _)
    apply max_le hf.1
    exact le_trans (natDegree_C_mul_le _ _) (cuspProbe_V n d (by omega)).1
  have hr' : r.natDegree<d-1 := by
    by_cases hz : r=0
    · simp [hz]; omega
    · rw [hr,natDegree_mul (pow_ne_zero _ X_ne_zero) hz,natDegree_X_pow] at hg
      omega
  obtain ⟨a,ha⟩ := shifted_reconstruct r (d-1) hr'
  refine ⟨c,a,?_⟩
  rw [← ha,← hr]
  unfold g
  ring

theorem curve_section_unique (n d : ℕ) (c e : ℂ) (a b : Fin (d-1)→ℂ)
    (h : C c*cuspProbe n+X^2*shiftedPolynomial a=
      C e*cuspProbe n+X^2*shiftedPolynomial b) :
    c=e ∧ a=b := by
  have hc := congrArg (fun f : ℂ[X]=>f.coeff 0) h
  have hc' : c*(cuspProbe n).coeff 0=e*(cuspProbe n).coeff 0 := by
    simpa [coeff_add,coeff_C_mul,pow_two,mul_assoc,coeff_X_mul_zero] using hc
  have he := mul_right_cancel₀ (cuspProbe_nonzero n) hc'
  subst e
  have hq := add_left_cancel h
  have hs := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) hq
  exact ⟨rfl,shiftedPolynomial_injective _ hs⟩

end FQHEResearch.JainCurveSectionBasis
