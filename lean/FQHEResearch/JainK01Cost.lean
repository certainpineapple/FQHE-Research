import FQHEResearch.JainK01Allowed

/-! Paper II, Appendix B. Counting distinct second-order rows gives
the lower endpoints of the local determinant spaces for p = 2. -/

open Finset
namespace FQHEResearch.JainK01Cost
open FQHEResearch.JainK01Tensor FQHEResearch.JainK01Rows
open FQHEResearch.JainK01Grade FQHEResearch.JainK01Allowed

variable {k p t : ℕ}

def cost (a : Label) := a.1 + (2-a.2.val)

def deficit (l : ℕ) := ∑ a ∈ range l ×ˢ (univ : Finset (Fin 3)), (l-cost a)

theorem row_count (l : ℕ) (a : Index k → Label) (hi : Function.Injective a) :
    (k+1)*l ≤ (∑ i, cost (a i)) + deficit l := by
  let s := univ.image a
  let b := range l ×ˢ (univ : Finset (Fin 3))
  have hb : ∑ i, (l-cost (a i)) ≤ deficit l := by
    rw [← sum_image (f:=fun z => l-cost z) hi.injOn]
    refine le_trans (b:=∑ z ∈ s ∪ b, (l-cost z))
      (sum_le_sum_of_subset (subset_union_left)) (le_of_eq ?_)
    symm
    apply sum_subset subset_union_right
    intro z _ hz
    have h : l ≤ z.1 := by simpa [b] using hz
    unfold cost
    omega
  have hc : ∑ _i : Index k, l ≤ ∑ i, (cost (a i) + (l-cost (a i))) :=
    sum_le_sum fun i _ => by omega
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hc
  omega

theorem grade_cost (l : ℕ) (a : Index k → Label) (hi : Function.Injective a)
    (hg : grade p t a) :
    (k+1)*l + p*(k+1).choose 2 ≤ t + 2*(k+1) + deficit l := by
  have he : ∑ i, (cost (a i) + (a i).2.val) = ∑ i, ((a i).1 + 2) :=
    sum_congr rfl fun i _ => by unfold cost; omega
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  unfold grade at hg
  have hh := row_count l a hi
  omega

theorem no_column (l : ℕ) (h : t + 2*(k+1) + deficit l < (k+1)*l + p*(k+1).choose 2) :
    graded k p t = ⊥ := by
  apply eq_bot_iff.mpr
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,hi,hg,rfl⟩
  exact (not_lt_of_ge (grade_cost l a hi hg) h).elim

def minimum : ℕ → ℕ
  | 4 => 8
  | 5 => 16
  | 6 => 26
  | 7 => 39
  | 8 => 54
  | 9 => 71
  | 10 => 91
  | _ => 0

theorem below_minimum (h : t < minimum (k+1)) : graded k 2 t = ⊥ := by
  have hd₂ : deficit 2 = 4 := by decide
  have hd₃ : deficit 3 = 10 := by decide
  have hd₄ : deficit 4 = 19 := by decide
  have hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
    unfold minimum at h
    split at h <;> omega
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num [minimum] at h
  all_goals first
    | (apply no_column 2; rw [hd₂]; norm_num [Nat.choose_two_right]; omega)
    | (apply no_column 3; rw [hd₃]; norm_num [Nat.choose_two_right]; omega)
    | (apply no_column 4; rw [hd₄]; norm_num [Nat.choose_two_right]; omega)

end FQHEResearch.JainK01Cost
