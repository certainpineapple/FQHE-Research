import FQHEResearch.ChargedF05Minimum

/-! W.F at the two centers 0,1. Retaining only derivative rows of
degrees 0 and 1 leaves too few ordinary labels at the witness grade. -/

namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA05LocalRows

variable {n p : ℕ}

abbrev Label := Bool × ℕ

def index (x : Label) := if x.1 then x.2 else x.2+2

private theorem index_injective {b : Fin (n+1) → Label} (hb : Function.Injective b)
    (h : ∀ i, (b i).1 = true → (b i).2 ≤ 1) : Function.Injective (index ∘ b) := by
  intro i j he
  apply hb
  have hi := h i
  have hj := h j
  simp only [Function.comp_apply,index] at he
  cases ei : (b i).1 <;> cases ej : (b j).1 <;>
    simp [ei,ej] at he hi hj <;> apply Prod.ext <;> (try simp [ei,ej]) <;> omega

private theorem row_rank {f : Fin (n+1) → ℕ} (h : StrictMono f)
    (i : Fin (n+1)) : i.val ≤ f i := by
  induction i using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h (Fin.castSucc_lt_succ j)))

theorem reduced_weight {b : Fin (n+1) → Label} (hb : Function.Injective b)
    (h : ∀ i, (b i).1 = true → (b i).2 ≤ 1) :
    (n+1).choose 2 < (∑ i, ordinaryWeight (b i)) + (n+1) := by
  let σ := Tuple.sort (index ∘ b)
  have hs := (Tuple.monotone_sort (index ∘ b)).strictMono_of_injective
    ((index_injective hb h).comp σ.injective)
  have he : (∑ i : Fin (n+1), i.val) = (n+1).choose 2 := by
    simpa only [Finset.sum_range_id,Nat.choose_two_right] using
      Fin.sum_univ_eq_sum_range (fun i => i) (n+1)
  have hc : (∑ _i : Fin (n+1), 1 : ℕ) = n+1 := by simp
  rw [← he,← Equiv.sum_comp σ (fun i => ordinaryWeight (b i))]
  conv_rhs => rhs; rw [← hc]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0,Finset.mem_univ _,by simp⟩
  have hle : i.val ≤ index (b (σ i)) := row_rank hs _
  unfold index at hle
  unfold ordinaryWeight
  split_ifs at * <;> omega

theorem grade_weight (hp : 1 ≤ p) (hn : 3 ≤ n+1)
    (b : Fin (n+1) → Label)
    (hz : MvPolynomial.homogeneousComponent (target p (n+1))
      (localDet p (ordinary ∘ b)) ≠ 0) :
    (∑ i, ordinaryWeight (b i)) + (n+1) = (n+1).choose 2 := by
  have h := localDet_grade p _ _ (ordinaryWeight ∘ b) (fun i => ordinary_grade (b i)) hz
  simp only [Function.comp_apply,target] at h
  have ht : (n+1)*(n+1-3) + (n+1)*3 = (n+1)^2 := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hn,sq]
  have hm : (p-1)*(n+1).choose 2 + (n+1).choose 2 = p*(n+1).choose 2 := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp]
  have := choose_two (n+1)
  omega

end FQHEResearch.OrbitalWindow
