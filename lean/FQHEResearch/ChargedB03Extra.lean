import FQHEResearch.ChargedB03Ordinary
import FQHEResearch.ChargedB05Reader

/-! The extra highest vector. The minor at one more flux reads
one on the auxiliary top wedge and zero on the whole ordinary space. -/

namespace FQHEResearch.SingleHole
open JainA02RelativeIdeal JainA02PhysicalHilbert JainA05LocalRows
open Exciton hiding Peak

variable {q m p J : ℕ} (d : Fin q ≃ Fin m ⊕ Fin (m+2))

noncomputable def innerRows (D : ℕ) := block d (slope (D+1) (m-1))

theorem inner_K (D : ℕ) (hm : 1 ≤ m) (i : Fin q) :
    InK D m (innerRows d D i) := by
  have he : innerRows d D i ∈ chargedOriginalRowSpace (m-1) ((D+1:ℕ):ℂ) := by
    unfold innerRows block
    cases d i with
    | inl a => exact e_low _ (by omega : a.val ≤ m-1)
    | inr a => exact upper_low _ (by omega : a.val ≤ m-1+2)
  let r := innerRows d D i
  change chargedCoeffBound (m-1+2) r.1 ∧ chargedCoeffBound (m-1+3) r.2 ∧
    r.1.coeff (m-1+1) = -((D+1:ℕ):ℂ)*r.2.coeff (m-1+2) at he
  rw [show m-1+2=m+1 by omega,show m-1+3=m+2 by omega,
    Nat.sub_add_cancel hm,Nat.cast_add,Nat.cast_one] at he
  exact he

theorem outside (hp : 1 ≤ p) (hm : m+5 ≤ q+1) (hm' : 1 ≤ m) :
    theta p m (innerRows d (p*q)) ∉ ordinary p m q := by
  let s := slope (p*q+1) (m-1)
  obtain ⟨L,hL,h⟩ := read_theta hp hm (coordinate d s)
  have he := h _ (inner_K d (p*q) hm')
  unfold innerRows at he
  change L _ = (Matrix.of (fun i j => coordinate d s j (block d s i))).det at he
  rw [block_minor,Matrix.det_one] at he
  intro hT
  exact one_ne_zero (he.symm.trans (LinearMap.mem_ker.mp (hL hT)))

theorem extra_peak (hp : 1 ≤ p) (hm : m+5 ≤ q+1) (hm' : 1 ≤ m)
    (hw : (q+1)*(m+2) = 2*(m+3)+m*(m+1)+(m+2)*(m+1)+J) :
    ∃ z : H q (p*q+m), Peak J z ∧ z ∈ admitted p m q ∧ z ∈ (sector p m q)ᗮ ∧
      coherent p m (head (e m) (innerRows d (p*q))) - polynomial _ _ z ∈ ordinary p m q := by
  have ht := inner_K d (p*q) hm'
  have hc : Closed (innerRows d (p*q)) := block_closed _ _
  have hb : m+4 ≤ q+1 := by omega
  have hh : (q+1)*(m+2) = 2*(m+3+∑ i,grade d i)+J := by
    rw [mul_add 2,twice_grade,show m+2-1=m+1 by omega]
    omega
  obtain ⟨z,hz,he⟩ := theta_peak hp hb hm' _ ht (outside d hp hm hm') (hc.theta hp hb ht)
    (theta_weight p _ _ (block_grade d _) hh)
  exact ⟨z,⟨hz.ne,hz.raise,hz.weight⟩,hz.mem,hz.extra,he⟩

end FQHEResearch.SingleHole
