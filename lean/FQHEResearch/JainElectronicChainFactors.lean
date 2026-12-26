import FQHEResearch.JainElectronicLocalChoices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace FQHEResearch.JainElectronicChainFactors
open FQHEResearch.JainElectronicLocalChoices
open FQHEResearch.JainElectronicEnumeration
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor

noncomputable def lowerInput {n q : ℕ} (π : Fin q → Equiv.Perm (Fin n × Bool))
    (o : Fin n → Equiv.Perm Bool) (i : Fin n) : ℝ :=
  inputExponent π (alignment o (i,false))

noncomputable def upperInput {n q : ℕ} (π : Fin q → Equiv.Perm (Fin n × Bool))
    (o : Fin n → Equiv.Perm Bool) (i : Fin n) : ℝ :=
  inputExponent π (alignment o (i,true))

noncomputable def lowerCoordinate {n q : ℕ}
    (π : Fin q → Equiv.Perm (Fin n × Bool))
    (o : Fin n → Equiv.Perm Bool) (i : Fin n) : ℝ :=
  (lowerInput π o i-2*(q : ℝ)*(i.val : ℝ))/(q : ℝ)

theorem oriented_input_sum {n q : ℕ} (π : Fin q → Equiv.Perm (Fin n × Bool))
    (hp : pairPreserving π) (o : Fin n → Equiv.Perm Bool) (i : Fin n) :
    lowerInput π o i+upperInput π o i=4*(q : ℝ)*(i.val : ℝ)+(q : ℝ) := by
  have hh := actual_input_pair π hp i
  have hnat : inputExponent π (i,false)+inputExponent π (i,true)=q*(2*i.val)+q*(2*i.val)+q := by
    omega
  have hreal := congrArg (fun x : ℕ => (x : ℝ)) hnat
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hreal
  have hne : (o i).symm false≠(o i).symm true := by
    intro h
    exact Bool.false_ne_true ((o i).symm.injective h)
  unfold lowerInput upperInput
  change (inputExponent π (i,(o i).symm false) : ℝ)+
    (inputExponent π (i,(o i).symm true) : ℝ)=_
  cases h : (o i).symm false <;> cases k : (o i).symm true
  · exact (hne (h.trans k.symm)).elim
  · nlinarith
  · nlinarith
  · exact (hne (h.trans k.symm)).elim

theorem lower_input_coordinate {n q : ℕ} (hq : 0<q)
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (o : Fin n → Equiv.Perm Bool) (i : Fin n) :
    lowerInput π o i=2*(q : ℝ)*(i.val : ℝ)+(q : ℝ)*lowerCoordinate π o i := by
  have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
  unfold lowerCoordinate
  field_simp [hqR]
  <;> ring

theorem upper_input_coordinate {n q : ℕ} (hq : 0<q)
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (hp : pairPreserving π)
    (o : Fin n → Equiv.Perm Bool) (i : Fin n) :
    upperInput π o i=2*(q : ℝ)*(i.val : ℝ)+(q : ℝ)-(q : ℝ)*lowerCoordinate π o i := by
  have hs := oriented_input_sum π hp o i
  rw [lower_input_coordinate hq] at hs
  nlinarith

/-- Exact neighboring physical row minor, with its previously
verified common row factor M+2 retained. -/
theorem internal_groupFactor_coordinate {n q : ℕ} (hn : 0<n) (hq : 0<q)
    (M : ℝ) (π : Fin q → Equiv.Perm (Fin n × Bool)) (hp : pairPreserving π)
    (o : Fin n → Equiv.Perm Bool) (g : Fin (n+1)) (hg : 0<g.val) (hgn : g.val<n) :
    groupFactor hn M (fun c => (inputExponent π c : ℝ)) o g =
      (M+2)*(q : ℝ)*(1+lowerCoordinate π o ⟨g.val-1,by omega⟩+
        lowerCoordinate π o ⟨g.val,hgn⟩) := by
  simp only [groupFactor,show g.val≠0 by omega,show g.val≠n by omega,dif_neg]
  change (M+2)*(lowerInput π o ⟨g.val,hgn⟩-
    upperInput π o ⟨g.val-1,by omega⟩)=_
  rw [lower_input_coordinate hq,upper_input_coordinate hq π hp]
  have h1 : 1≤g.val := hg
  simp only [Nat.cast_sub h1,Nat.cast_one]
  ring

/-- Left endpoint physical derivative output. With t the
upper-input residual the endpoint weight is q-t. -/
theorem left_groupFactor_coordinate {n q : ℕ} (hn : 0<n) (hq : 0<q)
    (M : ℝ) (π : Fin q → Equiv.Perm (Fin n × Bool))
    (o : Fin n → Equiv.Perm Bool) :
    groupFactor hn M (fun c => (inputExponent π c : ℝ)) o (0 : Fin (n+1)) =
      (q : ℝ)*lowerCoordinate π o ⟨0,hn⟩ := by
  simp only [groupFactor,Fin.val_zero,dif_pos rfl]
  change lowerInput π o ⟨0,hn⟩=_
  rw [lower_input_coordinate hq]
  simp

/-- Right endpoint physical derivative, directly from its own
row weight at physical M=q(2n-1)+n-2, without assuming a global
reflection. This equals the same oriented-coordinate endpoint
weight as on the left. -/
theorem right_groupFactor_coordinate {n q : ℕ} (hn : 0<n) (hq : 0<q)
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (hp : pairPreserving π)
    (o : Fin n → Equiv.Perm Bool) :
    groupFactor hn ((q : ℝ)*(2*(n : ℝ)-1)+(n : ℝ)-2)
      (fun c => (inputExponent π c : ℝ)) o ⟨n,Nat.lt_succ_self n⟩ =
      (q : ℝ)*lowerCoordinate π o ⟨n-1,by omega⟩ := by
  simp only [groupFactor,show n≠0 by omega,dif_neg,dif_pos rfl]
  change (q : ℝ)*(2*(n : ℝ)-1)+(n : ℝ)-2+2-(n : ℝ)-
    upperInput π o ⟨n-1,by omega⟩=_
  rw [upper_input_coordinate hq π hp]
  have h1 : 1≤n := hn
  simp only [Nat.cast_sub h1,Nat.cast_one]
  ring

end FQHEResearch.JainElectronicChainFactors
