import FQHEResearch.JainCurveSectionBasis
import FQHEResearch.JainCuspNormal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

open Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA02CurveRealization
open FQHEResearch.JainCuspSections
open FQHEResearch.JainCuspShiftedPowers
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainCurveSectionBasis

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Physical §3 probe coefficients: one all-D cusp section
and d−1 shifted-power R(DR)^j sections. -/
noncomputable def sectionOf {d : ℕ} (n : ℕ)
    (z : ℂ×(Fin (d-1)→ℂ)) : ℂ[X] :=
  C z.1*cuspProbe n+X^2*shiftedPolynomial z.2

theorem sectionOf_injective (n d : ℕ) : Function.Injective (@sectionOf d n) := by
  intro z w h
  obtain ⟨h1,h2⟩ := curve_section_unique n d z.1 w.1 z.2 w.2 h
  exact Prod.ext h1 h2

theorem sectionOf_V (n d : ℕ) (hd : 2≤d) (z : ℂ×(Fin (d-1)→ℂ)) :
    V n d (sectionOf n z) := by
  constructor
  · unfold sectionOf
    apply le_trans (natDegree_add_le _ _)
    apply max_le
    · exact le_trans (natDegree_C_mul_le _ _) (cuspProbe_V n d (by omega)).1
    · have h := shiftedPolynomial_degree (by omega : 0<d-1) z.2
      have he := natDegree_mul_le (p:=(X:ℂ[X])^2) (q:=shiftedPolynomial z.2)
      rw [natDegree_X_pow] at he
      omega
  · unfold sectionOf
    have hp := (cuspProbe_V n d (by omega)).2
    simp only [coeff_add,coeff_C_mul,pow_two,mul_assoc,coeff_X_mul_zero,coeff_X_mul,add_zero]
    linear_combination z.1*hp

/-- Coefficient coordinates on the actual dual W, built from
the genuine measured linear functionals. -/
noncomputable def probeCombination {d : ℕ}
    (probe0 : W→ₗ[ℂ]ℂ) (probeJ : Fin (d-1)→W→ₗ[ℂ]ℂ) :
    (ℂ×(Fin (d-1)→ℂ))→ₗ[ℂ](W→ₗ[ℂ]ℂ) where
  toFun z:=z.1•probe0+∑ j,z.2 j•probeJ j
  map_add' := by
    intro z w
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro r z
    change (r*z.1)•probe0+(∑ j,(r*z.2 j)•probeJ j)=r•(z.1•probe0+∑ j,z.2 j•probeJ j)
    simp only [smul_smul,smul_add,Finset.smul_sum]

/-- The actual measured basis values are exactly evaluation
of the corresponding section polynomial. -/
theorem probe_eval {d : ℕ} (n : ℕ) (v : W) (x : ℂ)
    (probe0 : W→ₗ[ℂ]ℂ) (probeJ : Fin (d-1)→W→ₗ[ℂ]ℂ)
    (h₀ : probe0 v=(cuspProbe n).eval x)
    (h : ∀ j,probeJ j v=x^2*(-(x+2))^j.val)
    (z : ℂ×(Fin (d-1)→ℂ)) :
    probeCombination probe0 probeJ z v=(sectionOf n z).eval x := by
  change (z.1•probe0+∑ j,z.2 j•probeJ j) v=(sectionOf n z).eval x
  unfold sectionOf shiftedPolynomial
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,
    eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_finset_sum,h₀,h]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [T] <;> ring

/-- Exact injectivity of the physical probe coordinate map
on the independent dual coefficients. A vanishing linear
combination would be a nonzero polynomial with infinitely
many distinct physical q roots. -/
theorem probeCombination_injective {d : ℕ} (n : ℕ)
    (v : ℕ→W) (t : ℕ→ℂ) (ht : Function.Injective t)
    (probe0 : W→ₗ[ℂ]ℂ) (probeJ : Fin (d-1)→W→ₗ[ℂ]ℂ)
    (h₀ : ∀ q,probe0 (v q)=(cuspProbe n).eval (t q))
    (h : ∀ q j,probeJ j (v q)=(t q)^2*(-(t q+2))^j.val) :
    Function.Injective (probeCombination probe0 probeJ) := by
  intro z w he
  apply sectionOf_injective n d
  have hzero : sectionOf n z-sectionOf n w=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective ht).mono
    intro x hx
    obtain ⟨q,rfl⟩ := hx
    change (sectionOf n z-sectionOf n w).eval (t q)=0
    rw [eval_sub,← probe_eval n (v q) (t q) probe0 probeJ (h₀ q) (h q),
      ← probe_eval n (v q) (t q) probe0 probeJ (h₀ q) (h q),he,sub_self]
  exact sub_eq_zero.mp hzero

/-- The original Eq4 realization follows from the separately
proved physical dimension upper bound and these actual
measurement identities. Every dual functional has one unique
V_n polynomial, and conversely every V_n polynomial is measured.
No six-body Eq19 or A03 rank input. -/
theorem curve_realization (n d : ℕ) (hd : 2≤d)
    (hUpper : Module.finrank ℂ W≤d)
    (v : ℕ→W) (t : ℕ→ℂ) (ht : Function.Injective t)
    (probe0 : W→ₗ[ℂ]ℂ) (probeJ : Fin (d-1)→W→ₗ[ℂ]ℂ)
    (h₀ : ∀ q,probe0 (v q)=(cuspProbe n).eval (t q))
    (h : ∀ q j,probeJ j (v q)=(t q)^2*(-(t q+2))^j.val) :
    Module.finrank ℂ W=d ∧
    (∀ L : W→ₗ[ℂ]ℂ,∃! f : ℂ[X],V n d f ∧ ∀ q,L (v q)=f.eval (t q)) ∧
    (∀ f : ℂ[X],V n d f→∃ L : W→ₗ[ℂ]ℂ,∀ q,L (v q)=f.eval (t q)) := by
  let A:=ℂ×(Fin (d-1)→ℂ)
  let G : A→ₗ[ℂ](W→ₗ[ℂ]ℂ):=probeCombination probe0 probeJ
  have hg := probeCombination_injective n v t ht probe0 probeJ h₀ h
  have hA : Module.finrank ℂ A=d := by unfold A; simp [Module.finrank_prod,Module.finrank_pi_fintype]; omega
  have hD : Module.finrank ℂ (W→ₗ[ℂ]ℂ)=Module.finrank ℂ W := Subspace.dual_finrank_eq
  have hg' : Function.Injective G:=hg
  have hlo := LinearMap.finrank_le_finrank_of_injective hg'
  rw [hA,hD] at hlo
  have hEq : Module.finrank ℂ W=d := le_antisymm hUpper hlo
  have hdim : Module.finrank ℂ A=Module.finrank ℂ (W→ₗ[ℂ]ℂ) := by rw [hA,hD,hEq]
  have hsur : Function.Surjective G :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=G) hdim).mp hg'
  refine ⟨hEq,?_,?_⟩
  · intro L
    obtain ⟨z,hz⟩ := hsur L
    refine ⟨sectionOf n z,⟨sectionOf_V n d hd z,?_⟩,?_⟩
    · intro q; rw [← hz]; exact probe_eval n (v q) (t q) probe0 probeJ (h₀ q) (h q) z
    · intro f hf
      have hzero : f-sectionOf n z=0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        apply (Set.infinite_range_of_injective ht).mono
        intro x hx
        obtain ⟨q,rfl⟩ := hx
        change (f-sectionOf n z).eval (t q)=0
        rw [eval_sub,← hf.2 q,← probe_eval n (v q) (t q) probe0 probeJ (h₀ q) (h q),hz,sub_self]
      exact sub_eq_zero.mp hzero
  · intro f hf
    obtain ⟨c,a,hf'⟩ := curve_section_reconstruct n d hd f hf
    refine ⟨G (c,a),?_⟩
    intro q
    rw [hf']
    exact probe_eval n (v q) (t q) probe0 probeJ (h₀ q) (h q) (c,a)

end FQHEResearch.JainA02CurveRealization
