import FQHEResearch.LaughlinE04Delta

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

/-- Here a+b=N, the polar window has L+1 orbitals and the opposite window
has M+1 orbitals numbered from the other pole. -/
structure Polar (a b m r L M : ℕ) : Prop where
  odd : m+1 = 2*r
  denominator : 2 ≤ r
  flux : L + M + 1 = m * (a + b - 1)
  lower : 1 ≤ L
  upper : L + 2 ≤ a + b

variable {a b m r L M u : ℕ}

lemma Polar.vacuum (h : Polar 0 b m r L M) : r*(b-1) ≤ M := by
  obtain ⟨hm,hr,hf,_,hu⟩ := h
  simp only [zero_add] at hf hu
  have hh : 1*(b-1) ≤ (m-r)*(b-1) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul] at hh
  omega

lemma Polar.mirror (h : Polar a b m r L M) (hb : 0 < b) (ha : 0 < a)
    (hu : L = u + r*(a-1)) : M + u = (r-1)*(a+b) + r*(b-1) := by
  have hf := h.flux
  have hm := h.odd
  have hr := h.denominator
  have ha' : a-1+1 = a := by omega
  have hb' : b-1+1 = b := by omega
  have hab : a+b-1+1 = a+b := by omega
  have hr' : r-1+1 = r := by omega
  nlinarith [congrArg (fun x => m*x) hab, congrArg (fun x => r*x) ha',
    congrArg (fun x => r*x) hb', congrArg (fun x => x*(a+b)) hr',
    congrArg (fun x => x*(a+b)) hm]

/-- Either area alone controls the opposite specialization, or the
degree bound of the elementary product does. -/
lemma Polar.room (h : Polar a b m r L M) (ha : 0 < a) (hu : L = u + r*(a-1)) :
    0 < b ∧ a+u ≤ b ∧ ∃ v, M = v + r*(b-1) ∧ (a*u ≤ v ∨ a*(r*(r-1)) ≤ v) := by
  have hr := h.denominator
  have hN := h.upper
  have h1 := Nat.mul_le_mul_right (a-1) hr
  have hab : a+u ≤ b := by omega
  have hb : 0 < b := by omega
  have he := h.mirror hb ha hu
  have hl : u ≤ (r-1)*(a+b) :=
    le_trans (by omega : u ≤ a+b) (Nat.le_mul_of_pos_left _ (by omega))
  let v := (r-1)*(a+b)-u
  have hv : v+u = (r-1)*(a+b) := Nat.sub_add_cancel hl
  refine ⟨hb,hab,v,by omega,?_⟩
  rcases le_total u (r-1) with hlow | hhigh
  · left
    have hsmall := Nat.mul_le_mul hlow (by omega : a+1 ≤ a+b)
    nlinarith
  · right
    have haux := Nat.mul_le_mul_left (r-1) hN
    have hu' : L+2 = r*a + (u-(r-1)) + 1 := by
      have hA : r*(a-1) + r = r*a := by
        rw [← Nat.mul_succ, show (a-1).succ = a by omega]
      omega
    rw [hu'] at haux
    have hbig := Nat.le_mul_of_pos_left (u-(r-1)) (show 0 < r-1 by omega)
    have hh := Nat.sub_add_cancel hhigh
    nlinarith [show (r-1)*(r*a) = a*(r*(r-1)) by ring]

end FQHEResearch.LaughlinE04
