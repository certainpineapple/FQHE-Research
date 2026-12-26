import FQHEResearch.ChargedCenterDivision
import FQHEResearch.JainPairPrefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace FQHEResearch.JainCuspSections
open Polynomial

/-- Eq4, written in exact coefficient coordinates of complex
polynomials; coefficient 1 equals the derivative at zero. -/
def V (n d : ℕ) (f : ℂ[X]) : Prop :=
  f.natDegree≤d ∧ 2*f.coeff 1+(n:ℂ)*f.coeff 0=0

def target (n d : ℕ) (t : ℂ) (f : ℂ[X]) : Prop :=
  V n d f ∧ f.eval t=0

theorem V_eq_original (n d : ℕ) (f : ℂ[X]) :
    V n d f ↔ f.natDegree≤d ∧ 2*f.derivative.eval 0+(n:ℂ)*f.eval 0=0 := by
  have h0 : f.coeff 0=f.eval 0 := coeff_zero_eq_eval_zero f
  have h1 : f.derivative.eval 0=f.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  simp [V,h0,h1]

/-- Actual degree-three factor of the kernel of cusp evaluation
in the target hyperplane, including zero-polynomial exception. -/
theorem cusp_factor (t : ℂ) : ((X^2*(X-C t) : ℂ[X])).natDegree=3 := by
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero t),
    natDegree_X_pow,natDegree_X_sub_C]

theorem target_kernel_factor (n d : ℕ) (t : ℂ) (ht : t≠0)
    (f : ℂ[X]) (hf : target n d t f) (h0 : f.eval 0=0) :
    ∃ g : ℂ[X], f=X^2*(X-C t)*g ∧ (g=0 ∨ 3+g.natDegree≤d) := by
  have hc0 : f.coeff 0=0 := by rwa [coeff_zero_eq_eval_zero]
  have hc1 : f.coeff 1=0 := by
    have h := hf.1.2
    rw [hc0,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hdiv : (X : ℂ[X])∣f := by
    have h : X-C (0:ℂ) ∣ f := by rw [dvd_iff_isRoot]; exact h0
    simpa using h
  obtain ⟨g,hg⟩ := hdiv
  have hg0 : g.coeff 0=0 := by
    rw [hg,coeff_X_mul] at hc1
    exact hc1
  have hdiv' : (X : ℂ[X])∣g := by
    have h : X-C (0:ℂ)∣g := by
      rw [dvd_iff_isRoot]
      change g.eval 0=0
      rwa [← coeff_zero_eq_eval_zero]
    simpa using h
  obtain ⟨h,hh⟩ := hdiv'
  have hF : f=X^2*h := by rw [hg,hh,pow_two,mul_assoc]
  have ht' := hf.2
  rw [hF,eval_mul,eval_pow,eval_X] at ht'
  have hr : h.eval t=0 := (mul_eq_zero.mp ht').resolve_left (pow_ne_zero _ ht)
  have hdiv'' : X-C t ∣ h := by rw [dvd_iff_isRoot]; exact hr
  obtain ⟨r,hr⟩ := hdiv''
  have hR : f=X^2*(X-C t)*r := by rw [hF,hr,mul_assoc]
  refine ⟨r,hR,?_⟩
  by_cases hz : r=0
  · exact Or.inl hz
  · right
    have hdeg := hf.1.1
    rw [hR,natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero t)) hz,
      cusp_factor] at hdeg
    exact hdeg

/-- Conversely every literal X²(X−t) quotient of the correct
degree lies in the kernel. For d=2 only the zero quotient fits. -/
theorem target_kernel_from_factor (n d : ℕ) (t : ℂ) (g : ℂ[X])
    (hg : g=0 ∨ 3+g.natDegree≤d) :
    target n d t (X^2*(X-C t)*g) ∧ (X^2*(X-C t)*g).eval 0=0 := by
  have hdeg : (X^2*(X-C t)*g : ℂ[X]).natDegree≤d := by
    rcases hg with hz|hb
    · simp [hz]
    · apply le_trans natDegree_mul_le
      rwa [cusp_factor]
  have h0 : (X^2*(X-C t)*g : ℂ[X]).coeff 0=0 := by
    rw [coeff_zero_eq_eval_zero]
    simp
  have h1 : (X^2*(X-C t)*g : ℂ[X]).coeff 1=0 := by
    have he : (X^2*(X-C t)*g : ℂ[X])=X*(X*((X-C t)*g)) := by ring
    rw [he,coeff_X_mul,coeff_X_mul_zero]
  refine ⟨⟨⟨hdeg,?_⟩,?_⟩,?_⟩
  · simp [h0,h1]
  · simp
  · simp

/-- The exact normalized polynomial witness in Eq6. Its value
at the cusp is c while it vanishes at the target parameter. -/
noncomputable def cuspSection (n : ℕ) (t c : ℂ) : ℂ[X] :=
  C c-C ((n:ℂ)*c/2)*X-C ((c-(n:ℂ)*c*t/2)/t^2)*X^2

theorem cuspSection_target (n d : ℕ) (hd : 2≤d) (t c : ℂ) (ht : t≠0) :
    target n d t (cuspSection n t c) ∧ (cuspSection n t c).eval 0=c := by
  have hb : (cuspSection n t c).natDegree≤2 := by
    unfold cuspSection
    apply le_trans (natDegree_sub_le _ _)
    apply max_le
    · apply le_trans (natDegree_sub_le _ _)
      apply max_le
      · simp
      · exact le_trans (natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (natDegree_C_mul_le _ _) (by simp)
  refine ⟨⟨⟨hb.trans hd,?_⟩,?_⟩,?_⟩
  · simp [cuspSection,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X] <;> ring
  · simp [cuspSection]
    field_simp [ht]
    <;> ring
  · simp [cuspSection]

/-- Literal Eq6 exactness and surjectivity: no geometric theorem
or cohomology vanishing is assumed. The cusp value is arbitrary,
the kernel exactly X²(X−t) times degree ≤d−3 (zero for d=2). -/
theorem target_kernel_iff (n d : ℕ) (t : ℂ) (ht : t≠0) (f : ℂ[X]) :
    (target n d t f ∧ f.eval 0=0) ↔
    ∃ g : ℂ[X], f=X^2*(X-C t)*g ∧ (g=0 ∨ 3+g.natDegree≤d) := by
  constructor
  · rintro ⟨hf,h0⟩
    exact target_kernel_factor n d t ht f hf h0
  · rintro ⟨g,rfl,hg⟩
    exact target_kernel_from_factor n d t g hg

theorem target_cusp_surjective (n d : ℕ) (hd : 2≤d) (t : ℂ) (ht : t≠0) :
    ∀ c : ℂ, ∃ f : ℂ[X], target n d t f ∧ f.eval 0=c := by
  intro c
  exact ⟨cuspSection n t c,cuspSection_target n d hd t c ht⟩

end FQHEResearch.JainCuspSections
