import FQHEResearch.JainElectronicEnumeration
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace FQHEResearch.JainElectronicLocalChoices
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainElectronicEnumeration

def residual {n q : ℕ} (π : Fin q → Equiv.Perm (Fin n × Bool))
    (f : Fin q) (i : Fin n) (b : Bool) : ℕ :=
  if (π f (i,b)).2 then 1 else 0

def swapCount {n q : ℕ} (π : Fin q → Equiv.Perm (Fin n × Bool))
    (i : Fin n) : ℕ := ∑ f,residual π f i false

theorem residual_pair {n q : ℕ} (π : Fin q → Equiv.Perm (Fin n × Bool))
    (hp : pairPreserving π) (f : Fin q) (i : Fin n) :
    residual π f i false+residual π f i true=1 := by
  have hne : (π f (i,false)).2≠(π f (i,true)).2 := by
    intro h
    have he : π f (i,false)=π f (i,true) :=
      Prod.ext ((hp f i false).trans (hp f i true).symm) h
    have hh := congrArg Prod.snd ((π f).injective he)
    contradiction
  cases h : (π f (i,false)).2 <;> cases k : (π f (i,true)).2 <;>
    simp [residual,h,k] at hne ⊢

theorem actual_input_pair {n q : ℕ} (π : Fin q → Equiv.Perm (Fin n × Bool))
    (hp : pairPreserving π) (i : Fin n) :
    inputExponent π (i,false)=q*(2*i.val)+swapCount π i ∧
      inputExponent π (i,true)=q*(2*i.val)+(q-swapCount π i) ∧
      swapCount π i≤q := by
  have h (b : Bool) :
      inputExponent π (i,b)=q*(2*i.val)+∑ f,residual π f i b := by
    unfold inputExponent
    simp only [exponentLabel,residual,Finset.sum_add_distrib]
    have hp' (f : Fin q) : (π f (i,b)).1=i := hp f i b
    simp_rw [hp']
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] <;> simp
  have hs : (∑ f,residual π f i false)+(∑ f,residual π f i true)=q := by
    rw [← Finset.sum_add_distrib]
    simp only [residual_pair π hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] <;> simp
  unfold swapCount
  rw [h false,h true]
  omega

/-- Shifted Eq.(7) coefficients are precisely the pair choice
table in original lines 136–140. The physical count w is the
number of swapped Vandermonde copies in lower displacement order;
in a reversed row orientation it is q minus the early-particle count. -/
theorem interior_R_choices (q j w : ℕ) (hw : w≤q) (b : Bool) :
    (q*(2*j)+w+j+(if b then 1 else 0)=(2*q+1)*j ∧
      q*(2*j)+(q-w)+j+(if b then 0 else 1)=(2*q+1)*j+q+1) ↔
    (b=false ∧ w=0) := by
  have he : q*(2*j)+j=(2*q+1)*j := by ring
  cases b <;> simp <;> omega

theorem interior_S_choices (q j w : ℕ) (hw : w≤q) (b : Bool) :
    (q*(2*j)+w+j+(if b then 1 else 0)=(2*q+1)*j+1 ∧
      q*(2*j)+(q-w)+j+(if b then 0 else 1)=(2*q+1)*j+q) ↔
    (b=false ∧ w=1) ∨ (b=true ∧ w=0) := by
  have he : q*(2*j)+j=(2*q+1)*j := by ring
  cases b <;> simp <;> omega

/-- Left endpoint exponents (0,q-1), with one added for the
common particle factor. In the first case the lower row input
is 1, the upper input q-1; in the second it is q, upper input 0. -/
theorem left_boundary_choices (q w : ℕ) (hw : w≤q) (b : Bool) :
    (w+(if b then 1 else 0)=1 ∧ q-w+(if b then 0 else 1)=q) ↔
    (b=false ∧ w=1) ∨ (b=true ∧ w=0) := by
  cases b <;> simp <;> omega

/-- At j=n-1 the two fixed right boundary exponents are
(M_q-q+1,M_q). In shifted coordinates they are
((2q+1)j+1,(2q+1)j+q), thus the same support as S,
with the right upper endpoint weight used instead of the left. -/
theorem right_boundary_choices (q j w : ℕ) (hw : w≤q) (b : Bool) :
    (q*(2*j)+w+j+(if b then 1 else 0)=(2*q+1)*j+1 ∧
      q*(2*j)+(q-w)+j+(if b then 0 else 1)=(2*q+1)*j+q) ↔
    (b=false ∧ w=1) ∨ (b=true ∧ w=0) :=
  interior_S_choices q j w hw b

end FQHEResearch.JainElectronicLocalChoices
