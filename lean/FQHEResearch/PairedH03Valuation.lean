import FQHEResearch.PairedH03Displaced

/-! Exact order on a compatible labeling, for every nonzero complex t. -/

open Finset Polynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {n : ℕ}
  {u : I → Fin n × Bool} {B : Finset I} {K L : Finset (Fin n)}

theorem Fits.moved_card (H : Fits u B K L) : (moved u B).card = L.card := by
  have he (a) : (moved u B).filter (fun i => (u i).1 = a) = slots u a true ∩ B := by
    ext i
    simp [Prod.ext_iff,and_comm,and_assoc,and_left_comm]
  have hm := sum_fiberwise (moved u B) (fun i => (u i).1) (fun _ => 1)
  simpa only [he,sum_const,smul_eq_mul,mul_one,H.blueExtra,sum_bit] using hm.symm

theorem Fits.starts (H : Fits u B K L) {z : Fin n → ℂ} (hz : Function.Injective z)
    {c : ℂ} (hc : 1+c ≠ 0) :
    Starts (2*L.card) (paint (C c) (shift z ∘ u) univ B) := by
  choose r hr using H.red_exists
  let g := fun i => r (u i).1
  have hp (i) (hi : i ∈ ground u B) : g i ∉ B ∧ u (g i) = u i := by
    refine ⟨(hr _).1,(hr _).2.trans ?_⟩
    exact Prod.ext rfl (mem_ground.mp hi).2.symm
  have he (i) (hi : i ∈ ground u B) :
      Starts (bit L (u i).1) (blueRow (C c) (shift z ∘ u) univ B i (g i)) :=
    H.anchor_row hz _ hi (hp i hi).1 (hp i hi).2
  have h₁ := prod_starts _ _ he
  rw [H.order_sum] at h₁
  have h₂ := blue_starts (fun _ hi => H.moved_row hz hc hi)
  rw [H.moved_card] at h₂
  have hb : ground u B ⊆ B := filter_subset _ _
  rw [paint,forced_product (x:=shift z ∘ u) (g:=g) (C c) hb
    (fun i hi => ⟨(hp i hi).1,congrArg (shift z) (hp i hi).2.symm⟩)]
  rw [two_mul]
  simpa only [zero_add] using (H.red_starts hz).mul (h₁.mul h₂)

end FQHEResearch.PairedH03.Graph
