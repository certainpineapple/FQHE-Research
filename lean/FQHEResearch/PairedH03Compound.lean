import FQHEResearch.PairedH03Anchor
import FQHEResearch.PairedH03Internal

/-! Sum the same cluster costs over disjoint packets under a single
displacement. Inter-packet edges are left unrestricted. -/

open Finset Polynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {m n : ℕ} {A B D S : Finset I}
  {F G : ℂ[X]}

variable {u : I → Fin n × Bool} {v : I → Fin n} {p : I → I}
  {x : I → ℂ[X]}

def packet (v : I → Fin n) (j : Fin n) := univ.filter fun i => v i = j

def totalCost (v : I → Fin n) (B : Finset I) :=
  ∑ j, cost (packet v j).card (packet v j ∩ B).card

theorem packet_sum (v : I → Fin n) (S : Finset I) (f : I → ℕ) :
    ∑ j, ∑ i ∈ packet v j ∩ S, f i = ∑ i ∈ S, f i := by
  have he (j) : packet v j ∩ S = S.filter fun i => v i = j := by
    ext; simp [packet,and_comm]
  simp only [he]
  exact sum_fiberwise S v f

theorem red_packets (h : ∀ j, together origin x (packet v j)) :
    red x (univ \ B) ∈ origin ^
      (∑ j, (packet v j \ B).card*((packet v j \ B).card-1)) := by
  let d := fun i => (packet v (v i) \ B).card - 1
  have he : ∑ j, (packet v j \ B).card*((packet v j \ B).card-1) =
      ∑ i ∈ univ \ B, d i := by
    rw [← packet_sum v (univ \ B) d]
    apply sum_congr rfl
    intro j _
    rw [show packet v j ∩ (univ \ B) = packet v j \ B by ext; simp]
    symm
    calc
      _ = ∑ _ ∈ packet v j \ B, ((packet v j \ B).card-1) := by
        apply sum_congr rfl
        intro i hi
        simp only [d,show v i = j from (mem_filter.mp (mem_sdiff.mp hi).1).2]
      _ = _ := by simp
  rw [he]
  apply prod_order
  intro i hi
  have hm : i ∈ packet v (v i) \ B := by simp [packet,(mem_sdiff.mp hi).2]
  unfold d
  rw [← card_erase_of_mem hm]
  apply row_order (erase_subset_erase _ (sdiff_subset_sdiff (subset_univ _) (Subset.refl B)))
  exact fun j hj => h _ i (mem_sdiff.mp hm).1 _ (mem_sdiff.mp (mem_erase.mp hj).2).1

theorem blue_packets (h : ∀ j, together origin x (packet v j)) (z : ℂ[X]) :
    blueTerm z x univ B B p ∈ origin ^
      (∑ j, inside (packet v j) (packet v j ∩ B) p) := by
  let d := fun i => (((packet v (v i)).erase i).erase (p i)).card
  have he : ∑ j, inside (packet v j) (packet v j ∩ B) p = ∑ i ∈ B, d i := by
    rw [← packet_sum v B d]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i hi
    simp only [d,show v i = j from (mem_filter.mp (mem_inter.mp hi).1).2]
  rw [he]
  apply prod_order
  intro i _
  apply Ideal.mul_mem_left
  unfold d
  apply row_order (erase_subset_erase _ (erase_subset_erase _ (subset_univ _)))
  exact fun j hj => h _ i (by simp [packet]) _ (mem_erase.mp (mem_erase.mp hj).2).2

theorem compound (u : I → Fin n × Bool) (z : Fin n → ℂ) (h : ℂ[X]) :
    X^totalCost (Prod.fst ∘ u) B ∣ paint h (shift z ∘ u) univ B := by
  let v := Prod.fst ∘ u
  have ht (j) : together origin (shift z ∘ u) (packet v j) := by
    intro i hi l hl
    have he := (mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm
    change (u i).1 = (u l).1 at he
    rw [origin,Ideal.mem_span_singleton,X_dvd_iff,coeff_sub]
    simp [shift_coeff,he]
  rw [paint_eq,← origin_iff]
  apply Submodule.sum_mem
  intro p _
  have hd := Ideal.mul_mem_mul (red_packets (B:=B) ht) (blue_packets (B:=B) (p:=p) ht h)
  rw [← pow_add,← sum_add_distrib] at hd
  exact lower (sum_le_sum (fun _ _ => cost_le _ _ _)) hd

end FQHEResearch.PairedH03.Graph
