import FQHEResearch.JainCuspSections
import FQHEResearch.ChargedMultiplyMatrix

open scoped BigOperators
namespace FQHEResearch.JainCuspShiftedPowers
open Polynomial FQHEResearch
open FQHEResearch.JainCuspSections

/-- The original translated variable -(X+2); substitution is
an involution, so its finite power coordinates are genuine. -/
noncomputable def T : ℂ[X] := C (-2)-X

noncomputable def shift : ℂ[X] →+* ℂ[X] :=
  Polynomial.eval₂RingHom (C : ℂ →+* ℂ[X]) T

theorem shift_C (c : ℂ) : shift (C c)=C c := by simp [shift]
theorem shift_X : shift X=T := by simp [shift]
theorem shift_T : shift T=X := by
  unfold T
  rw [map_sub,shift_C,shift_X]
  unfold T
  ring

noncomputable def shiftedPolynomial {d : ℕ} (a : Fin d→ℂ) : ℂ[X] :=
  ∑ j : Fin d,C (a j)*T^j.val

theorem shift_coordinatePolynomial {d : ℕ} (a : Fin d→ℂ) :
    shift (chargedCoefficientPolynomial a)=shiftedPolynomial a := by
  unfold chargedCoefficientPolynomial shiftedPolynomial
  simp only [map_sum,map_mul,map_pow,shift_C,shift_X]

theorem shift_shiftedPolynomial {d : ℕ} (a : Fin d→ℂ) :
    shift (shiftedPolynomial a)=chargedCoefficientPolynomial a := by
  unfold chargedCoefficientPolynomial shiftedPolynomial
  simp only [map_sum,map_mul,map_pow,shift_C,shift_T]

theorem shift_involutive (f : ℂ[X]) : shift (shift f)=f := by
  have he := chargedCoefficientPolynomial_reconstruct f (by omega : f.natDegree<f.natDegree+1)
  calc
    shift (shift f) = shift (shift (chargedCoefficientPolynomial (fun j : Fin (f.natDegree+1)=>f.coeff j.val))) :=
      congrArg (fun p=>shift (shift p)) he.symm
    _ = _ := by rw [shift_coordinatePolynomial,shift_shiftedPolynomial,he]

theorem T_degree_le : T.natDegree≤1 := by
  unfold T
  apply le_trans (natDegree_sub_le _ _)
  simp

theorem T_pow_degree_le (j : ℕ) : (T^j).natDegree≤j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    have h := natDegree_mul_le (p:=T^j) (q:=T)
    have ht := T_degree_le
    omega

theorem shiftedPolynomial_degree {d : ℕ} (hd : 0<d) (a : Fin d→ℂ) :
    (shiftedPolynomial a).natDegree<d := by
  unfold shiftedPolynomial
  have h : (∑ j : Fin d,C (a j)*T^j.val).natDegree≤d-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    calc
      _ ≤ (T^j.val).natDegree := natDegree_C_mul_le _ _
      _ ≤ j.val := T_pow_degree_le _
      _ ≤ d-1 := by have hj:=j.isLt; omega
  omega

theorem shift_degree (f : ℂ[X]) (d : ℕ) (hd : f.natDegree<d) :
    (shift f).natDegree<d := by
  have he := chargedCoefficientPolynomial_reconstruct f hd
  rw [← he,shift_coordinatePolynomial]
  exact shiftedPolynomial_degree (by omega) _

/-- Shifted powers span every genuine bounded-degree polynomial. -/
theorem shifted_reconstruct (f : ℂ[X]) (d : ℕ) (hd : f.natDegree<d) :
    ∃ a : Fin d→ℂ, f=shiftedPolynomial a := by
  have hs := shift_degree f d hd
  have he := chargedCoefficientPolynomial_reconstruct (shift f) hs
  have hh := congrArg shift he
  rw [shift_coordinatePolynomial,shift_involutive] at hh
  exact ⟨_,hh.symm⟩

/-- Shifted powers are linearly independent, not a numerical
rank computation. This is finite exact coefficient extraction. -/
theorem shiftedPolynomial_injective (d : ℕ) :
    Function.Injective (@shiftedPolynomial d) := by
  intro a b h
  have he := congrArg shift h
  rw [shift_shiftedPolynomial,shift_shiftedPolynomial] at he
  funext i
  rw [← chargedCoefficientPolynomial_coeff a i,he,chargedCoefficientPolynomial_coeff]

/-- Every cusp-vanishing target section is a unique linear
combination of the original kernel sections X²(X−t)T^j,
j=0,...,d−3. d=2 has only the zero kernel. -/
theorem target_kernel_shifted_span (n d : ℕ) (hd : 3≤d) (t : ℂ) (ht : t≠0)
    (f : ℂ[X]) (hf : target n d t f) (h0 : f.eval 0=0) :
    ∃ a : Fin (d-2)→ℂ, f=X^2*(X-C t)*shiftedPolynomial a := by
  obtain ⟨g,hg,hdeg⟩ := target_kernel_factor n d t ht f hf h0
  have h : g.natDegree<d-2 := by
    rcases hdeg with hz|hb
    · simp [hz]; omega
    · omega
  obtain ⟨a,ha⟩ := shifted_reconstruct g (d-2) h
  exact ⟨a,hg.trans (by rw [ha])⟩

theorem target_kernel_shifted_unique (d : ℕ) (t : ℂ) (a b : Fin (d-2)→ℂ)
    (h : X^2*(X-C t)*shiftedPolynomial a=X^2*(X-C t)*shiftedPolynomial b) :
    a=b := by
  apply shiftedPolynomial_injective (d-2)
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero t)) h

end FQHEResearch.JainCuspShiftedPowers
