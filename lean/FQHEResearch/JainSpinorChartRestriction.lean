import FQHEResearch.JainActualSpinorGenerators
import FQHEResearch.JainSphereChart

namespace FQHEResearch.JainSpinorChartRestriction
open FQHEResearch
open FQHEResearch.JainActualSpinorGenerators
open FQHEResearch.JainSphereChart
open FQHEResearch.JainSphereAngular
open MvPolynomial

/-- Actual evaluation of the four polynomial coordinates at the
analytic sphere spinor chart. -/
noncomputable def spinorPoint (x φ : ℝ) (i : Fin 4) : ℂ :=
  if i=0 then hol 1 0 x φ else if i=1 then hol 0 1 x φ
  else if i=2 then star (hol 1 0 x φ) else star (hol 0 1 x φ)

noncomputable def evalChart (x φ : ℝ) : P →+* ℂ :=
  MvPolynomial.eval (spinorPoint x φ)

theorem evaluate_A (a b : ℕ) (x φ : ℝ) :
    evalChart x φ (A a b)=star (hol 1 0 x φ)*hol a b x φ := by
  rw [hol_eq_spinor_powers a b x φ]
  unfold evalChart A u v ub
  simp only [map_mul,map_pow,MvPolynomial.eval_X]
  simp [spinorPoint,show (0:Fin 4) ≠ 1 by decide, show (0:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 0 by decide, show (1:Fin 4) ≠ 2 by decide, show (1:Fin 4) ≠ 3 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide, show (2:Fin 4) ≠ 3 by decide, show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide] <;> ring

theorem evaluate_B (a b : ℕ) (x φ : ℝ) :
    evalChart x φ (B a b)=star (hol 0 1 x φ)*hol a b x φ := by
  rw [hol_eq_spinor_powers a b x φ]
  unfold evalChart B u v vb
  simp only [map_mul,map_pow,MvPolynomial.eval_X]
  simp [spinorPoint,show (0:Fin 4) ≠ 1 by decide, show (0:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 0 by decide, show (1:Fin 4) ≠ 2 by decide, show (1:Fin 4) ≠ 3 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide, show (2:Fin 4) ≠ 3 by decide, show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide] <;> ring

noncomputable def radius : P := ub*u+vb*v

/-- Unit spinor radius in the actual analytic chart. -/
theorem evaluate_radius (x φ : ℝ) (hx0 : 0≤x) (hx1 : x≤1) :
    evalChart x φ radius=1 := by
  have hu : star (hol 1 0 x φ)*hol 1 0 x φ=
      ((1-x : ℝ):ℂ) := by
    rw [anti_u]
    change chartMode (1+1) (0+0) 0 x φ=_
    unfold chartMode
    rw [radialAmp_even 1 0 x hx0 hx1]
    simp [angularMode]
  have hv : star (hol 0 1 x φ)*hol 0 1 x φ=(x:ℂ) := by
    rw [anti_v]
    change chartMode (0+0) (1+1) ((1:ℤ)-1) x φ=_
    unfold chartMode
    rw [radialAmp_even 0 1 x hx0 hx1]
    simp [angularMode]
  have he : evalChart x φ radius =
      star (hol 1 0 x φ)*hol 1 0 x φ+star (hol 0 1 x φ)*hol 0 1 x φ := by
    unfold evalChart radius ub u vb v
    simp only [map_add,map_mul,MvPolynomial.eval_X]
    simp [spinorPoint,show (0:Fin 4) ≠ 1 by decide, show (0:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 0 by decide, show (1:Fin 4) ≠ 2 by decide, show (1:Fin 4) ≠ 3 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide, show (2:Fin 4) ≠ 3 by decide, show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide]
  rw [he,hu,hv]
  push_cast
  ring

/-- The actual infinitesimal generators are tangent: each
annihilates the unit-sphere defining radius polynomial. -/
theorem generator_radius :
    raise radius=0 ∧ lower radius=0 ∧ twiceZ radius=0 := by
  refine ⟨?_,?_,?_⟩ <;> simp only [raise,lower,twiceZ,radius,ub,u,vb,v,chargedPartial_add,chargedPartial_mul,chargedPartial_X] <;> simp only [show (0:Fin 4) ≠ 1 by decide, show (0:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 0 by decide, show (1:Fin 4) ≠ 2 by decide, show (1:Fin 4) ≠ 3 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide, show (2:Fin 4) ≠ 3 by decide, show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide, if_false,if_true,if_pos rfl,zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one] <;> ring

theorem raise_radius_mul (f : P) : raise ((radius-1)*f)=(radius-1)*raise f := by
  have hr := generator_radius.1
  have hs (i : Fin 4) : chargedPartial i (radius-1)=chargedPartial i radius := by
    have h := chargedPartial_add i (radius-1) (1:P)
    have h1 : chargedPartial i (1:P)=0 := by simpa using chargedPartial_C (q:=3) i 1
    rw [sub_add_cancel,h1,add_zero] at h
    exact h.symm
  unfold raise at hr ⊢
  simp only [chargedPartial_mul,hs]
  linear_combination f*hr

theorem lower_radius_mul (f : P) : lower ((radius-1)*f)=(radius-1)*lower f := by
  have hr := generator_radius.2.1
  have hs (i : Fin 4) : chargedPartial i (radius-1)=chargedPartial i radius := by
    have h := chargedPartial_add i (radius-1) (1:P)
    have h1 : chargedPartial i (1:P)=0 := by simpa using chargedPartial_C (q:=3) i 1
    rw [sub_add_cancel,h1,add_zero] at h
    exact h.symm
  unfold lower at hr ⊢
  simp only [chargedPartial_mul,hs]
  linear_combination f*hr

theorem twiceZ_radius_mul (f : P) : twiceZ ((radius-1)*f)=(radius-1)*twiceZ f := by
  have hr := generator_radius.2.2
  have hs (i : Fin 4) : chargedPartial i (radius-1)=chargedPartial i radius := by
    have h := chargedPartial_add i (radius-1) (1:P)
    have h1 : chargedPartial i (1:P)=0 := by simpa using chargedPartial_C (q:=3) i 1
    rw [sub_add_cancel,h1,add_zero] at h
    exact h.symm
  unfold twiceZ at hr ⊢
  simp only [chargedPartial_mul,hs]
  linear_combination f*hr

end FQHEResearch.JainSpinorChartRestriction
