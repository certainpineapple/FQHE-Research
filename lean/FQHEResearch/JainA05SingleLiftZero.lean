import FQHEResearch.JainA05FiveChart
import FQHEResearch.JainA05LocalOrders

/-! Paper I, §10. If the residual vanishes on one pair, symmetry
makes it divisible by the Vandermonde. This already puts the physical
polynomial in the row ideal, so no second division is needed. -/

open MvPolynomial
namespace FQHEResearch.JainA05SingleLift
open JainA02RelativeIdeal JainA02PhysicalDelta JainA02OperatorDeterminant
open JainA05LocalRows JainA05LocalKernel JainA05FiveChart
open JainA05RowSweep JainA05RowSpan JainA05RowPermutation JainA05Closure
open JainA08Occupation

variable {p q : ℕ}

theorem send_two {I : Type*} [DecidableEq I] {a b i j : I}
    (ha : a ≠ b) (hi : i ≠ j) : ∃ σ : Equiv.Perm I, σ a = i ∧ σ b = j := by
  let τ := Equiv.swap a i
  have h : τ a = i := Equiv.swap_apply_left _ _
  have hne : i ≠ τ b := h ▸ τ.injective.ne ha
  refine ⟨τ.trans (Equiv.swap (τ b) j),?_,?_⟩
  · rw [Equiv.trans_apply,h,Equiv.swap_apply_of_ne_of_ne hne hi]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left]

theorem single_factor {I : Type*} (g : Fin 5 → I) (h : g 0 = g 1) :
    ∃ f : Fin 1 ⊕ Fin 3 → I, g = f ∘ single := by
  refine ⟨Sum.elim (fun _ => g 0) ![g 2,g 3,g 4],?_⟩
  funext i
  fin_cases i
  · rfl
  · exact h.symm
  · rfl
  · rfl
  · rfl

theorem zero_divides {Q : P 4} (hs : ∀ σ : Equiv.Perm (Fin 5), rename σ Q = Q)
    (hz : rename single Q = 0) : Delta 4 ∣ Q := by
  rw [← charged_eq_Delta]
  apply chargedVandermonde_dvd_of_coincidences
  intro i j hij
  obtain ⟨σ,h₀,h₁⟩ := send_two (show (0 : Fin 5) ≠ 1 by decide) hij.ne
  have he : (chargedCollapse i j ∘ σ) 0 = (chargedCollapse i j ∘ σ) 1 := by
    simp [chargedCollapse,h₀,h₁,hij.ne]
  obtain ⟨f,hf⟩ := single_factor _ he
  rw [← hs σ, rename_rename,hf,← rename_rename,hz,map_zero]

theorem input_mem (H : P q) : H ∈ rowSpan H := by
  have he (l : List (Fin (q+1))) : sweep (fun i => localRow (E 1) i) l H = H := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [sweep,ih]; simp [localRow_apply,chargedRowAt,E,chargedLiftRow]
  have h := sweep_mem H (fun _ => E 1)
  rw [sweepRows_apply,he] at h
  exact h

theorem from_delta (hp : 1 ≤ p) {F : P q} (hs : Statistics p F) (hd : Delta q^p ∣ F) :
    F ∈ U q p := by
  refine (U_iff hp).mpr ⟨hs,?_⟩
  obtain ⟨g,hg⟩ := hd
  rw [hg,mul_comm,charged_eq_Delta]
  exact JainA05RowSpan.mul_mem _ (input_mem _)

theorem physical_stat (p : ℕ) {Q : P q}
    (hs : ∀ σ : Equiv.Perm (Fin (q+1)), rename σ Q = Q) :
    Statistics p (Delta q^(p-1)*Q) := by
  intro σ
  rw [map_mul,map_pow,hs,Delta_rename,mul_pow,mul_assoc]

theorem zero_lift (hp : 1 ≤ p) {Q : P 4}
    (hs : ∀ σ : Equiv.Perm (Fin 5), rename σ Q = Q) (hz : rename single Q = 0) :
    Delta 4^(p-1)*Q ∈ U 4 p := by
  apply from_delta hp (physical_stat p hs)
  obtain ⟨g,hg⟩ := zero_divides hs hz
  rw [hg,← mul_assoc,← pow_succ,Nat.sub_add_cancel hp]
  exact dvd_mul_right _ _

end FQHEResearch.JainA05SingleLift
