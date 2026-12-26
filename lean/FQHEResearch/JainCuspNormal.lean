import FQHEResearch.JainCuspSections
import FQHEResearch.JainNormal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

namespace FQHEResearch.JainCuspNormal
open Polynomial

/-- Polynomial form of the normal L_X in the original three
coordinates. The measured A,B,C are sections in V_n. -/
noncomputable def normalPolynomial (A B D : ℂ[X]) : ℂ[X] :=
  16*(X-1)*A+(12*X-8)*B+X^2*D

theorem normalPolynomial_eval (A B D : ℂ[X]) (x : ℂ) :
    (normalPolynomial A B D).eval x=
      16*(x-1)*A.eval x+(12*x-8)*B.eval x+x^2*D.eval x := by
  simp [normalPolynomial]

/-- Exact identity theorem in the polynomial ring, for the
infinite family of distinct physical q parameters. -/
theorem normalPolynomial_identically (A B D : ℂ[X]) (t : ℕ→ℂ)
    (ht : Function.Injective t)
    (h : ∀ k,16*(t k-1)*A.eval (t k)+(12*t k-8)*B.eval (t k)+
       (t k)^2*D.eval (t k)=0) :
    normalPolynomial A B D=0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective ht).mono
  intro z hz
  obtain ⟨k,rfl⟩ := hz
  change (normalPolynomial A B D).eval (t k)=0
  rw [normalPolynomial_eval]
  exact h k

/-- The physical parameter t_q=3+1/q for positive integral q
indeed yields an infinite set of distinct complex values. -/
noncomputable def physicalParameter (k : ℕ) : ℂ := 3+1/((k:ℂ)+1)

theorem physicalParameter_injective : Function.Injective physicalParameter := by
  intro k l h
  unfold physicalParameter at h
  have hk : (k:ℂ)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have hl : (l:ℂ)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero l)
  have he : 1/((k:ℂ)+1)=1/((l:ℂ)+1) := add_left_cancel h
  field_simp [hk,hl] at he
  exact he.symm

/-- Original cusp derivation (paper I lines283–289): the
two measured first-order data equations have determinant -64.
The first two section coefficients vanish at orders 0 and 1.
This is exact, with no analytic or finite sampling assumption. -/
theorem normal_cusp_zero (n : ℕ) (A B D : ℂ[X])
    (hA : 2*A.coeff 1+(n:ℂ)*A.coeff 0=0)
    (hB : 2*B.coeff 1+(n:ℂ)*B.coeff 0=0)
    (h : normalPolynomial A B D=0) :
    A.coeff 0=0 ∧ B.coeff 0=0 ∧ A.coeff 1=0 ∧ B.coeff 1=0 := by
  have h0 := congrArg (fun p : ℂ[X]=>p.coeff 0) h
  have h1 := congrArg (fun p : ℂ[X]=>p.coeff 1) h
  have h16 : C (16:ℂ)=(16:ℂ[X]) := by
    change C ((16:ℕ):ℂ)=((16:ℕ):ℂ[X]); exact map_natCast C 16
  have h12 : C (12:ℂ)=(12:ℂ[X]) := by
    change C ((12:ℕ):ℂ)=((12:ℕ):ℂ[X]); exact map_natCast C 12
  have h8 : C (8:ℂ)=(8:ℂ[X]) := by
    change C ((8:ℕ):ℂ)=((8:ℕ):ℂ[X]); exact map_natCast C 8
  have hrew : normalPolynomial A B D =
      C 16*(X*A)-C 16*A+C 12*(X*B)-C 8*B+X*(X*D) := by
    rw [h16,h12,h8]; unfold normalPolynomial; ring
  rw [hrew] at h0 h1
  change (C 16*(X*A)-C 16*A+C 12*(X*B)-C 8*B+X*(X*D)).coeff 0=(0:ℂ[X]).coeff 0 at h0
  change (C 16*(X*A)-C 16*A+C 12*(X*B)-C 8*B+X*(X*D)).coeff 1=(0:ℂ[X]).coeff 1 at h1
  simp only [coeff_add,coeff_sub,coeff_zero,coeff_C_mul,coeff_X_mul_zero,coeff_X_mul,zero_mul,mul_zero,zero_sub,add_zero,zero_add] at h0 h1
  have h1' : 16*A.coeff 0-16*A.coeff 1+12*B.coeff 0-8*B.coeff 1=0 := h1
  have h0' : -16*A.coeff 0-8*B.coeff 0=0 := by linear_combination h0
  have hdet : 16*A.coeff 0+12*B.coeff 0=0 := by
    linear_combination h1' + 8*hA + 4*hB + (n:ℂ)/2*h0'
  have ha : A.coeff 0=0 := by linear_combination (-3/16 : ℂ)*h0'-(1/8 : ℂ)*hdet
  have hb : B.coeff 0=0 := by linear_combination (1/4 : ℂ)*h0'+(1/4 : ℂ)*hdet
  refine ⟨ha,hb,?_,?_⟩
  · rw [ha,mul_zero,add_zero] at hA
    exact (mul_eq_zero.mp hA).resolve_left (by norm_num)
  · rw [hb,mul_zero,add_zero] at hB
    exact (mul_eq_zero.mp hB).resolve_left (by norm_num)

/-- Divisibility X² of the first two local section coordinates,
not just their values at the cusp. -/
theorem coeff01_dvd_X2 (P : ℂ[X]) (h0 : P.coeff 0=0) (h1 : P.coeff 1=0) :
    (X:ℂ[X])^2∣P := by
  have hd : (X:ℂ[X])∣P := by
    have hh : X-C (0:ℂ)∣P := by rw [dvd_iff_isRoot]; change P.eval 0=0; rwa [← coeff_zero_eq_eval_zero]
    simpa using hh
  obtain ⟨G,hG⟩ := hd
  rw [hG,coeff_X_mul] at h1
  have hd' : (X:ℂ[X])∣G := by
    have hh : X-C (0:ℂ)∣G := by rw [dvd_iff_isRoot]; change G.eval 0=0; rwa [← coeff_zero_eq_eval_zero]
    simpa using hh
  obtain ⟨R,hR⟩ := hd'
  exact ⟨R,by rw [hG,hR,pow_two,mul_assoc]⟩

theorem normal_cusp_dvd (n : ℕ) (A B D : ℂ[X])
    (hA : 2*A.coeff 1+(n:ℂ)*A.coeff 0=0)
    (hB : 2*B.coeff 1+(n:ℂ)*B.coeff 0=0)
    (h : normalPolynomial A B D=0) :
    (X:ℂ[X])^2∣A ∧ (X:ℂ[X])^2∣B := by
  obtain ⟨a,b,a',b'⟩ := normal_cusp_zero n A B D hA hB h
  exact ⟨coeff01_dvd_X2 A a a',coeff01_dvd_X2 B b b'⟩

end FQHEResearch.JainCuspNormal
