import FQHEResearch.StaticD06PolarMass
import FQHEResearch.StaticD06PolarSum

/-! Equality with the original labelled D.2 polar integral, on every
permitted spin lift. This includes lifts without exchange symmetry. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four StaticD01
noncomputable section

variable {p M a b : ℕ} {x : P 4} {F : Wave 4}

theorem term_integral (hf : F ∈ Lifts M x) (ha : a ≤ M) (hab : a+b < p)
    (h : (a+b)%2 = (p-1)%2) (e : Edge) (c : Spin) :
    (∑ k ∈ Finset.range 3, jetTerm p M e c F b k a) =
      planeWeight p / 2 * Four.jetEnergy e (seat e c) F a b := by
  obtain rfl|rfl|rfl|⟨j,rfl⟩ : b = 0 ∨ b = 1 ∨ b = 2 ∨ ∃ j, b = j+3 := by
    by_cases hb : b ≤ 2
    · omega
    exact .inr (.inr (.inr ⟨b-3,by omega⟩))
  · rw [integral_hol e c hf ha]
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
      jetTerm,if_pos (And.intro h hab),row_00,row_01,row_02,channelMass]
    norm_num [Nat.factorial]
    ring
  · rw [integral_bar e c hf ha]
    have h₁ := term_zero (M := M) (p := p) (a := a) (b := 1) (h := 1) e c F (by decide)
    have h₂ := term_zero (M := M) (p := p) (a := a) (b := 1) (h := 2) e c F (by decide)
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,h₁,h₂,add_zero,zero_add]
    rw [jetTerm,if_pos ⟨h,hab⟩,row_10]
    simp [channelMass,mul_assoc]
  · rw [integral_double e c hf ha]
    have h₁ := term_zero (M := M) (p := p) (a := a) (b := 2) (h := 1) e c F (by decide)
    have h₂ := term_zero (M := M) (p := p) (a := a) (b := 2) (h := 2) e c F (by decide)
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,h₁,h₂,add_zero,zero_add]
    rw [jetTerm,if_pos ⟨h,hab⟩,row_20]
    simp [channelMass,fockMass,mul_assoc]
    left
    rfl
  · rw [integral_high,mul_zero]
    exact Finset.sum_eq_zero fun _ _ => term_zero e c F (by omega)

theorem contact_integral (hp : 3 ≤ p) (hm : p ≤ M) (hf : F ∈ Lifts M x) (e : Edge) :
    pair p e F = planarContact p M e F := by
  rw [pair_seats,planarContact,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_orders p (fun a b => if (a+b+1)%2 = p%2 then Four.jetEnergy e (seat e c) F a b else 0),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum,Finset.sum_comm (s := Finset.range 3)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  by_cases h : (a+b)%2 = (p-1)%2 ∧ a+b < p
  · rw [if_pos h.2,if_pos (by omega)]
    exact (term_integral hf (by omega) h.2 h.1 e c).symm
  · have hz (k : ℕ) : jetTerm p M e c F b k a = 0 := if_neg h
    simp only [hz,Finset.sum_const_zero]
    split_ifs <;> first | omega | ring

end
end FQHEResearch.StaticD06
