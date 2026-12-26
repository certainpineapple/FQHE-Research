import FQHEResearch.JainPairPrefix
import Mathlib.Tactic.Positivity

namespace FQHEResearch.JainSlaterWeightedSum

open Polynomial
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainPairPrefix

/-- The physical p=2 pair choice after the common pair factor has
been changed from q to p. D is invariant by delta_pair_D_invariant;
R is the constant coefficient and S_2=D-3R. -/
noncomputable def physicalPairWeight (q : ℕ) (s : Bool) (f : ℝ → ℝ) : ℝ :=
  match s with
  | false => (markedPairBlock q f).coeff 0
  | true => (markedPairBlock q f).coeff 1+((q : ℝ)-2)*(markedPairBlock q f).coeff 0

theorem physicalPairWeight_eq (q : ℕ) (hq : 0<q) (s : Bool)
    (f : ℝ → ℝ) : physicalPairWeight q s f=rsWeight (q : ℝ) s f := by
  cases s with
  | false => simp [physicalPairWeight,rsWeight,markedPairBlock_R]
  | true =>
    simp only [physicalPairWeight,rsWeight]
    have hD := markedPairBlock_D q hq f
    rw [markedPairBlock_R] at hD ⊢
    calc
      _ = ((markedPairBlock q f).coeff 1+((q : ℝ)+1)*f 0)-3*f 0 := by ring
      _ = _ := by rw [hD]

/-- The exact endpoint signed polynomial sum, including the common
q from its adjacent repeated-row determinant. Left endpoint input
exponent is 0 or q-1. At the right endpoint the reflected coordinate
has the same formula; the reflection of the full Slater state is a
separate original physical step. -/
noncomputable def endpointRaw (q : ℕ) (u : ℝ) : ℝ :=
  endpointWeight q (fun t => 2*(q : ℝ)+(q : ℝ)*u-t)

theorem endpointRaw_exact (q : ℕ) (hq : 0<q) (u : ℝ) :
    endpointRaw q u = -((q : ℝ)^2)*(parameter (q : ℝ)+2*u) := by
  have hfun : (fun t : ℝ => 2*(q : ℝ)+(q : ℝ)*u-t) =
      fun t => (2*(q : ℝ)+(q : ℝ)*u)+(-1)*t := by funext t; ring
  rw [endpointRaw,hfun,endpointWeight_affine]
  unfold parameter
  have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
  field_simp [hqR]
  <;> ring

theorem rsSweep_scale (q c : ℝ) (w : List Bool) (f : ℝ → ℝ) :
    rsSweep q w (fun u => c*f u) = fun v => c*rsSweep q w f v := by
  induction w generalizing f with
  | nil => rfl
  | cons s w ih =>
    simp only [rsSweep]
    have hfun : (fun v => rsWeight q s (fun u => c*f u*(1+u+v))) =
        fun v => c*rsWeight q s (fun u => f u*(1+u+v)) := by
      funext v
      have he : (fun u => c*f u*(1+u+v)) =
          fun u => c*(f u*(1+u+v)) := by funext u; ring
      rw [he,rsWeight_scale]
    rw [hfun,ih]

/-- Actual weighted sum over a prefix of internal pair choices:
use the polynomial coefficient operation and retain the q in every
interior neighboring repeated-row minor. -/
noncomputable def rawSweep (q : ℕ) : List Bool → (ℝ → ℝ) → (ℝ → ℝ)
  | [],f => f
  | s::w,f => rawSweep q w
      (fun v => physicalPairWeight q s (fun u => f u*((q : ℝ)*(1+u+v))))

/-- Exact telescoping factor for all internal neighboring factors. -/
theorem rawSweep_exact (q : ℕ) (hq : 0<q) (w : List Bool) (f : ℝ → ℝ) :
    rawSweep q w f = fun v => (q : ℝ)^w.length*rsSweep (q : ℝ) w f v := by
  induction w generalizing f with
  | nil =>
    funext v
    simp [rawSweep,rsSweep]
  | cons s w ih =>
    simp only [rawSweep,rsSweep,List.length_cons]
    rw [ih]
    have hfun : (fun v => physicalPairWeight q s (fun u => f u*((q : ℝ)*(1+u+v)))) =
        fun v => (q : ℝ)*rsWeight (q : ℝ) s (fun u => f u*(1+u+v)) := by
      funext v
      rw [physicalPairWeight_eq q hq]
      have he : (fun u => f u*((q : ℝ)*(1+u+v))) =
          fun u => (q : ℝ)*(f u*(1+u+v)) := by funext u; ring
      rw [he,rsWeight_scale]
    rw [hfun,rsSweep_scale]
    funext v
    rw [pow_succ]
    ring

/-- Raw nonempty-word signed local sum after the common row factor
(M+2) has been removed from each interior determinant. Both
endpoint sums and all adjacent factors are present. -/
noncomputable def rawAmplitude (q : ℕ) (w : List Bool) (s : Bool) : ℝ :=
  physicalPairWeight q s (fun u => rawSweep q w (endpointRaw q) u*endpointRaw q u)

/-- The two endpoint sums and the internal q factors telescope to a
single common nonzero scalar, independent of the selected R/S word.
No division by the word's own possibly-zero coefficient is used. -/
theorem rawAmplitude_factor (q : ℕ) (hq : 0<q) (w : List Bool) (s : Bool) :
    rawAmplitude q w s =
      (q : ℝ)^w.length*(q : ℝ)^4*(parameter (q : ℝ))^2*
        rsAmplitude (q : ℝ) w s := by
  have hx : parameter (q : ℝ)≠0 := by unfold parameter; positivity
  have hleft : endpointRaw q = fun u => -((q : ℝ)^2)*(parameter (q : ℝ)+2*u) := by
    funext u
    exact endpointRaw_exact q hq u
  unfold rawAmplitude
  rw [physicalPairWeight_eq q hq]
  simp only [hleft,rawSweep_exact q hq,rsSweep_scale]
  have he :
      (fun u => (q : ℝ)^w.length*
        (-((q : ℝ)^2)*rsSweep (q : ℝ) w (fun v => parameter (q : ℝ)+2*v) u)*
        (-((q : ℝ)^2)*(parameter (q : ℝ)+2*u))) =
      (fun u => ((q : ℝ)^w.length*(q : ℝ)^4*parameter (q : ℝ))*
        (rsSweep (q : ℝ) w (fun v => parameter (q : ℝ)+2*v) u*
          (1+2*u/parameter (q : ℝ)))) := by
    funext u
    field_simp [hx]
    <;> ring <;> simp
  rw [he,rsWeight_scale]
  unfold rsAmplitude
  field_simp [hx]
  <;> ring <;> simp

theorem rsSweep_allR_zero (q : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    rsSweep q (List.replicate k false) f 0=f 0 := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,rsSweep,ih]
    simp [rsWeight]

theorem rsAmplitude_allR (q : ℝ) (hx : parameter q≠0) (k : ℕ) :
    rsAmplitude q (List.replicate k false) false=1 := by
  unfold rsAmplitude
  simp only [rsWeight]
  rw [rsSweep_allR_zero]
  simp [hx]

/-- Division by the actual all-R weighted sum, not by a free
normalization constant, is exactly the accepted A04 transfer
amplitude. The common (M+2) row determinant factors cancel as well
when they are restored. -/
theorem rawAmplitude_root_ratio (q : ℕ) (hq : 0<q) (w : List Bool) (s : Bool) :
    rawAmplitude q w s/rawAmplitude q (List.replicate w.length false) false =
      rsAmplitude (q : ℝ) w s := by
  have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
  have hx : parameter (q : ℝ)≠0 := by unfold parameter; positivity
  rw [rawAmplitude_factor q hq,rawAmplitude_factor q hq,
    rsAmplitude_allR (q : ℝ) hx,List.length_replicate,mul_one]
  have hc : (q : ℝ)^w.length*(q : ℝ)^4*(parameter (q : ℝ))^2≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hqR) (pow_ne_zero _ hqR)) (pow_ne_zero _ hx)
  apply (div_eq_iff hc).2
  ring

end FQHEResearch.JainSlaterWeightedSum
