import FQHEResearch.StaticD05Four
import FQHEResearch.StaticD06Limit

/-! Cancellation of all the 3+1 terms before restriction to statistics.
For general p the independent contacts cannot be dropped. -/

namespace FQHEResearch.StaticD06
open StaticD03 StaticD03.Plane StaticD05 StaticD05.Four
noncomputable section

def edgeMinimum (p M : ℕ) (x : P 4) (e : Fin 6) :=
  onePair (ends e).1 (ends e).2 p M x

def singles (p M : ℕ) (x : P 4) := ∑ e, edgeMinimum p M x e

def extra (p M : ℕ) (x : P 4) (t : Fin 7) :=
  cluster p M t x - ∑ e, if Inside t e then edgeMinimum p M x e else 0

def fullExtra (p M : ℕ) (x : P 4) := joined p M x - singles p M x

def matchesEnergy (p M : ℕ) (x : P 4) := extra p M x 4 + extra p M x 5 + extra p M x 6

theorem extra_nonneg {p M : ℕ} {x : P 4} (hx : Relative 4 M x) (t : Fin 7) :
    0 ≤ extra p M x t := by
  rw [extra,sub_nonneg,cluster]
  refine le_minimum (S := Lifts M x) ⟨_,lowest_mem hx⟩ ?_
  intro G hG
  apply Finset.sum_le_sum
  intro e _
  split
  · exact minimum_le (fun _ _ => contact_nonneg _ _ _) hG
  · exact le_rfl

theorem full_extra_nonneg {p M : ℕ} {x : P 4} (hx : Relative 4 M x) :
    0 ≤ fullExtra p M x := by
  rw [fullExtra,sub_nonneg,joined]
  refine le_minimum (S := Lifts M x) ⟨_,lowest_mem hx⟩ ?_
  intro G hG
  exact Finset.sum_le_sum fun e _ => minimum_le (fun _ _ => contact_nonneg _ _ _) hG

theorem cancel_triples (p M : ℕ) (x : P 4) :
    connectedFour p M x - matchesEnergy p M x =
      fullExtra p M x - ∑ t, extra p M x t := by
  let A := fun t => cluster p M t x
  let E := edgeMinimum p M x
  let S := fun t => ∑ e, if Inside t e then E e else 0
  have hc : ∀ e, ((if Inside 0 e then 1 else 0) + (if Inside 1 e then 1 else 0) +
      (if Inside 2 e then 1 else 0) + (if Inside 3 e then 1 else 0) : ℕ) = 2 := by decide
  have ht : S 0 + S 1 + S 2 + S 3 = 2 * ∑ e, E e := by
    unfold S
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have h := hc e
    split_ifs at h ⊢ <;> first | contradiction | omega | ring
  have h₁ : (∑ t : Fin 7, if t.val < 4 then A t else 0) =
      A 0 + (A 1 + (A 2 + A 3)) := by
    simp (config := {decide := true}) only [Fin.sum_univ_succ,Fin.sum_univ_zero,ite_true,ite_false,add_zero]
    <;> rfl
  have h₂ (g : Fin 7 → ℝ) : (∑ t, g t) =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + g 6))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    <;> rfl
  change joined p M x - (∑ t : Fin 7, if t.val < 4 then A t else 0) + (∑ e, E e) -
    (A 4 - S 4 + (A 5 - S 5) + (A 6 - S 6)) =
    joined p M x - (∑ e, E e) - ∑ t, (A t - S t)
  rw [h₁,h₂]
  linarith only [ht]

theorem comparison_error {p M : ℕ} {x : P 4} {η : ℝ}
    (hl : (1-η) * fullExtra p M x ≤ ∑ t, extra p M x t)
    (hu : (∑ t, extra p M x t) ≤ (1+η) * fullExtra p M x) :
    |connectedFour p M x - matchesEnergy p M x| ≤ η * fullExtra p M x := by
  rw [cancel_triples,abs_le]
  constructor <;> linarith only [hl,hu]

theorem comparison_uniform {p M : ℕ} {x : P 4} {η L : ℝ}
    (hx : Relative 4 M x) (hη : 0 ≤ η)
    (hbare : (∑ e, pair p e (lowest x)) ≤ L)
    (hl : (1-η) * fullExtra p M x ≤ ∑ t, extra p M x t)
    (hu : (∑ t, extra p M x t) ≤ (1+η) * fullExtra p M x) :
    |connectedFour p M x - matchesEnergy p M x| ≤ η * L := by
  refine (comparison_error hl hu).trans (mul_le_mul_of_nonneg_left ?_ hη)
  have hs : 0 ≤ singles p M x := Finset.sum_nonneg fun e _ =>
    le_minimum (S := Lifts M x) ⟨_,lowest_mem hx⟩ fun _ _ => contact_nonneg _ _ _
  refine (sub_le_self _ hs).trans (le_trans ?_ hbare)
  exact minimum_le (fun _ _ => Finset.sum_nonneg fun _ _ => contact_nonneg _ _ _) (lowest_mem hx)

end
end FQHEResearch.StaticD06
