import FQHEResearch.ChargedB09SynthesisReadout
import FQHEResearch.ChargedB09Test

namespace FQHEResearch.ChargedB09

def fullReverse : Equiv.Perm (Fin 8) :=
  (((Equiv.swap (0:Fin 8) 7).trans (Equiv.swap 1 6)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 4)

theorem fullReverse_sign : Equiv.Perm.sign fullReverse = 1 := by
  rw [fullReverse,Equiv.Perm.sign_trans,Equiv.Perm.sign_trans,Equiv.Perm.sign_trans,
    Equiv.Perm.sign_swap (by decide : (0:Fin 8) ≠ 7),
    Equiv.Perm.sign_swap (by decide : (1:Fin 8) ≠ 6),
    Equiv.Perm.sign_swap (by decide : (2:Fin 8) ≠ 5),
    Equiv.Perm.sign_swap (by decide : (3:Fin 8) ≠ 4)]
  norm_num

theorem fullReverse_halvesA : halfIndicesA.map fullReverse = halfIndicesB := by decide +kernel
theorem fullReverse_halvesB : halfIndicesB.map fullReverse = halfIndicesA := by decide +kernel

def reversePerm (v : ThreePerm) : ThreePerm :=
  (fullReverse.trans v.1,fullReverse.trans v.2.1,fullReverse.trans v.2.2)

def reversePermEquiv : ThreePerm ≃ ThreePerm where
  toFun := reversePerm
  invFun v := (fullReverse.symm.trans v.1,fullReverse.symm.trans v.2.1,fullReverse.symm.trans v.2.2)
  left_inv v := by
    apply Prod.ext
    · apply Equiv.ext; intro i; simp [reversePerm]
    · apply Prod.ext <;> apply Equiv.ext <;> intro i <;> simp [reversePerm]
  right_inv v := by
    apply Prod.ext
    · apply Equiv.ext; intro i; simp [reversePerm]
    · apply Prod.ext <;> apply Equiv.ext <;> intro i <;> simp [reversePerm]

theorem reversePerm_input (v : ThreePerm) (i : Fin 8) :
    Promotion.input (p:=2) (q:=7) (literalCopies (reversePerm v)) i =
      Promotion.input (p:=2) (q:=7) (literalCopies v) (fullReverse i) := by
  apply Fin.ext
  rw [literalCopies_input,literalCopies_input]
  rfl

theorem physicalNonzero_reverse (k : ℕ) (R : Fin 8 → ℕ)
    (e : Fin 8 → Fin 18) (v : ThreePerm) :
    physicalNonzero k R (e ∘ fullReverse) (reversePerm v) ↔ physicalNonzero k R e v := by
  unfold physicalNonzero
  simp only [reversePerm_input,reversePerm,Equiv.trans_apply,Function.comp_apply]
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := fullReverse.surjective i
    exact h j
  · intro h i
    exact h (fullReverse i)

theorem physicalSummand_reverse (k : ℕ) (R : Fin 8 → ℕ)
    (e : Fin 8 → Fin 18) (v : ThreePerm) :
    physicalSummand k R (e ∘ fullReverse) (reversePerm v) = physicalSummand k R e v := by
  unfold physicalSummand
  rw [literalCopies_sign,literalCopies_sign]
  simp only [reversePerm_input,reversePerm,Equiv.trans_apply,Equiv.Perm.sign_trans,
    fullReverse_sign,mul_one,one_mul,Function.comp_apply]
  congr 2
  exact Equiv.prod_comp fullReverse (fun i => literalRows k R (v.2.2 i)
    (Promotion.input (p:=2) (q:=7) (literalCopies v) i) (e i))

theorem halfHighA_reverse (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm) :
    halfHighA k R (reversePerm v) = halfHighB k R v := by
  unfold halfHighA halfHighB permLabels
  rw [← fullReverse_halvesA,List.map_map]
  rfl

theorem halfHighB_reverse (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm) :
    halfHighB k R (reversePerm v) = halfHighA k R v := by
  unfold halfHighA halfHighB permLabels
  rw [← fullReverse_halvesB,List.map_map]
  rfl

theorem physicalBlockCoeff_reverse (k h j : ℕ) (R : Fin 8 → ℕ)
    (e : Fin 8 → Fin 18) :
    physicalBlockCoeff k h j R (e ∘ fullReverse) = physicalBlockCoeff k j h R e := by
  classical
  unfold physicalBlockCoeff
  conv_lhs => rw [← Equiv.sum_comp reversePermEquiv]
  apply Finset.sum_congr rfl
  intro v _
  change (if physicalNonzero k R (e ∘ fullReverse) (reversePerm v) ∧
      halfHighA k R (reversePerm v)=h ∧ halfHighB k R (reversePerm v)=j then
      physicalSummand k R (e ∘ fullReverse) (reversePerm v) else 0) = _
  rw [physicalNonzero_reverse,halfHighA_reverse,halfHighB_reverse,physicalSummand_reverse]
  by_cases h₁ : physicalNonzero k R e v <;>
    by_cases h₂ : halfHighA k R v=j <;>
    by_cases h₃ : halfHighB k R v=h <;>
    simp only [h₁,h₂,h₃,true_and,and_true,false_and,and_false,if_true,if_false]

/-- Original one-side optimization exchanges the two full halves.
The induced eight-site reversal is even, including all three signs. -/
theorem block_selected_swap (k r h j : ℕ) (hlen : (occupied k r).length = 8)
    (hr : r < 2^(14+2*k)) (hb : 14+2*k ≤ 22) (e : Fin 8 → Fin 18) :
    pairing (selectedRowProbe r)
      (block k (halfIndicesB.map (fun i => (e i).val))
        (halfIndicesA.map (fun i => (e i).val)) h j) =
    pairing (selectedRowProbe r)
      (block k (halfIndicesA.map (fun i => (e i).val))
        (halfIndicesB.map (fun i => (e i).val)) j h) := by
  have heA : halfIndicesA.map (fun i => ((e ∘ fullReverse) i).val) =
      halfIndicesB.map (fun i => (e i).val) := by
    rw [← fullReverse_halvesA,List.map_map]
    rfl
  have heB : halfIndicesB.map (fun i => ((e ∘ fullReverse) i).val) =
      halfIndicesA.map (fun i => (e i).val) := by
    rw [← fullReverse_halvesB,List.map_map]
    rfl
  conv_lhs => rw [← heA,← heB,block_physicalCoeff k r h j hlen hr hb (e ∘ fullReverse),
    physicalBlockCoeff_reverse]
  exact (block_physicalCoeff k r j h hlen hr hb e).symm

theorem lastColumn_contract_eq (x : ℕ → ℂ) (k h j : ℕ) (a b : Half) :
    pairing x (contract (lastColumn k a h) (minor k b j)) =
      pairing x (block k a b h j) := by
  cases a with
  | nil => rfl
  | cons ea es => rw [block,minor,contract_combine]; rfl

def electronicProbe (e : Fin 8 → Fin 18) : Probe :=
  (halfIndicesA.map (fun i => (e i).val),halfIndicesB.map (fun i => (e i).val))

theorem ordinary_readout_selected (r : ℕ) (e : Fin 8 → Fin 18) :
    pairing (selectedRowProbe r) (ordinary (electronicProbe e)) =
      pairing (selectedRowProbe r) (readout 2 0 (electronicProbe e).1 (electronicProbe e).2) := by
  simp [ordinary,readout,show List.range 1 = [0] by decide]

theorem single_readout_selected (k r : ℕ) (hlen : (occupied k r).length = 8)
    (hr : r < 2^(14+2*k)) (hb : 14+2*k ≤ 22) (e : Fin 8 → Fin 18) :
    pairing (selectedRowProbe r) (single k (electronicProbe e)) =
      pairing (selectedRowProbe r) (readout k 1 (electronicProbe e).1 (electronicProbe e).2) := by
  unfold single
  rw [pairing_append,oneSide_eq,oneSide_eq]
  simp only [electronicProbe]
  rw [block_selected_swap k r 1 0 hlen hr hb e]
  simp [readout,show List.range 2 = [0,1] by decide,add_comm]

theorem double_readout_selected (r : ℕ) (hlen : (occupied 2 r).length = 8)
    (hr : r < 2^18) (e : Fin 8 → Fin 18) :
    pairing (selectedRowProbe r) (double (electronicProbe e)) =
      pairing (selectedRowProbe r) (readout 2 2 (electronicProbe e).1 (electronicProbe e).2) := by
  unfold double
  simp only [pairing_append,lastColumn_contract_eq,electronicProbe]
  rw [block_selected_swap 2 r 2 0 hlen hr (by decide) e]
  simp [readout,show List.range 3 = [0,1,2] by decide,add_comm,add_left_comm,add_assoc]

end FQHEResearch.ChargedB09
