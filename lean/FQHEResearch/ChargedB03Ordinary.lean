import FQHEResearch.ChargedB03Raise
import FQHEResearch.ChargedB03Peaks
import FQHEResearch.ChargedB05Weight
import FQHEResearch.ChargedB05Peak

/-! The two first-order orbital lists give electronic highest
vectors. Their nonvanishing is certified by the B01 row minors. -/

namespace FQHEResearch.SingleHole
open JainA02PhysicalHilbert JainA02RelativeIdeal JainA02FluxOperators JainA05LocalRows
open Exciton hiding Peak

variable {l u q m p J : ℕ}

theorem twice_grade (d : Fin q ≃ Fin l ⊕ Fin u) :
    2 * (∑ i,grade d i) = l*(l+1) + u*(u-1) := by
  rw [grade_sum,mul_add,mul_add,twice_pairs,twice_pairs]
  cases l with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one]; ring

theorem block_weight (p m : ℕ) (d : Fin (q+1) ≃ Fin l ⊕ Fin u) (s : ℂ)
    (h : (q+1)*(m+2) = l*(l+1)+u*(u-1)+J) :
    zLinear (p*q+m) Finset.univ (localDet p (block d s)) =
      (J:ℂ) • localDet p (block d s) := by
  have hh : (q+1)*(m+2) = 2*(grade d 0 + ∑ i : Fin q,grade d i.succ) + J := by
    rw [← Fin.sum_univ_succ,twice_grade d]
    exact h
  have he := det_weight p (block d s 0) (Fin.tail (block d s)) _
    (fun i => grade d i.succ) (block_grade d s 0) (fun i => block_grade d s i.succ) hh
  simpa only [head,Fin.cons_self_tail] using he

theorem ordinary_peak (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (d : Fin (q+1) ≃ Fin l ⊕ Fin u) (hl : l ≤ m+1) (hu : u ≤ m+3)
    (hw : (q+1)*(m+2) = l*(l+1)+u*(u-1)+J) :
    ∃ x : H q (p*q+m), Peak J x ∧ x ∈ sector p m q ∧
      polynomial _ _ x = localDet p (block d (slope (p*q) m)) := by
  let s := slope (p*q) m
  have ho : localDet p (block d s) ∈ ordinary p m q :=
    ordinary_mem hp hm _ (block_low d _ hl hu)
  let x := physicalEquiv q (p*q+m) ⟨_,ordinary_flux hp hm ho⟩
  have he : polynomial _ _ x = localDet p (block d s) := polynomial_eq _
  refine ⟨x,⟨?_,?_,?_⟩,?_,he⟩
  · intro h
    rw [h,map_zero] at he
    exact block_ne d hp hm hl hu he.symm
  · apply polynomial_injective
    rw [polynomial_up,he,map_zero]
    exact (block_closed d s).raise p
  · apply polynomial_injective
    rw [polynomial_twiceZ,map_smul,he]
    exact block_weight _ _ d s hw
  · rw [sector,Submodule.mem_comap,he]
    exact ho

end FQHEResearch.SingleHole
