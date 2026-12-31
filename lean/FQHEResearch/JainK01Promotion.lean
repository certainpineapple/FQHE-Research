import FQHEResearch.JainK01Cost
import FQHEResearch.JainK01Witness

/-! Appendix C, n=3. A degree-72 determinant has exactly one
promotion from the cost-three rows to the cost-four rows. -/

open Finset
namespace FQHEResearch.JainK01Promotion
open FQHEResearch
open JainK01Rows JainK01Tensor JainK01Grade JainK01Cost JainK01Witness

def ground : Finset Label :=
  {(0,2),(0,1),(1,2),(0,0),(1,1),(2,2),(1,0),(2,1),(3,2)}

theorem mem_ground (l : Label) : l ∈ ground ↔ cost l ≤ 3 := by
  obtain ⟨a,r⟩ := l
  fin_cases r <;> simp [ground,cost] <;> omega

theorem cost_sum {a : Index 8 → Label} (ha : Function.Injective a) (hg : grade 2 72 a) :
    ∑ l ∈ univ.image a, cost l = 18 := by
  rw [sum_image ha.injOn]
  have he : ∑ i, (cost (a i) + (a i).2.val) = ∑ i, ((a i).1 + 2) :=
    sum_congr rfl fun i _ => by unfold cost; omega
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  norm_num [grade,Nat.choose_two_right] at hg
  omega

theorem diff (s t : Finset Label) :
    (∑ l ∈ s \ t, cost l) + ∑ l ∈ s ∩ t, cost l = ∑ l ∈ s, cost l := by
  have he : s \ t = s \ (s ∩ t) := by ext; simp
  rw [he,sum_sdiff inter_subset_left]

theorem promotion {s : Finset Label} (hs : s.card = 9) (hc : ∑ l ∈ s, cost l = 18) :
    ∃ a b, cost a = 3 ∧ cost b = 4 ∧ s = insert b (ground.erase a) := by
  have hg : ground.card = 9 := by decide
  have hw : ∑ l ∈ ground, cost l = 17 := by decide
  have hi := card_inter_add_card_sdiff s ground
  have hj := card_inter_add_card_sdiff ground s
  have he := diff s ground
  have hf := diff ground s
  rw [inter_comm] at hj hf
  have hl : (∑ _l ∈ s \ ground, 4) ≤ ∑ l ∈ s \ ground, cost l := by
    refine sum_le_sum fun l h => ?_
    have := (mem_sdiff.mp h).2
    rw [mem_ground] at this
    omega
  have hu : (∑ l ∈ ground \ s, cost l) ≤ ∑ _l ∈ ground \ s, 3 :=
    sum_le_sum fun l h => (mem_ground l).mp (mem_sdiff.mp h).1
  rw [sum_const,smul_eq_mul] at hl hu
  have hn : (s \ ground).card ≠ 0 := by
    intro hz
    have hz' : (ground \ s).card = 0 := by omega
    rw [card_eq_zero.mp hz,sum_empty] at he
    rw [card_eq_zero.mp hz',sum_empty] at hf
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (ground \ s).card = 1 by omega)
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (s \ ground).card = 1 by omega)
  simp only [ha,sum_singleton,card_singleton] at hf hu
  simp only [hb,sum_singleton,card_singleton] at he hl
  refine ⟨a,b,by omega,by omega,?_⟩
  ext l
  have h₁ := Finset.ext_iff.mp ha l
  have h₂ := Finset.ext_iff.mp hb l
  simp only [mem_sdiff,mem_singleton,mem_insert,mem_erase] at *
  tauto

end FQHEResearch.JainK01Promotion
