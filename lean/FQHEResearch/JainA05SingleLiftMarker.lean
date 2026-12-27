import FQHEResearch.JainA05SingleLiftSweep

/-! The marker exponent increases by p+1 across the three columns.
Lower prefix bounds force the assignment D₁,D₂,D₃ in this order. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05SingleLift
open JainA02RelativeIdeal JainA05LocalRows JainA05PairSweep JainA05RowSweep

variable {p : ℕ} {σ : Perm (Fin 5)}

def shifts (σ : Perm (Fin 5)) (i : Fin 3) := (σ i.succ.succ).val - 2

theorem shifts_val (h₀ : σ 0 = 0) (h₁ : σ 1 = 1) (i : Fin 3) :
    (σ i.succ.succ).val = shifts σ i + 2 := by
  have ha : σ i.succ.succ ≠ 0 := by rw [← h₀]; exact σ.injective.ne (by simp)
  have hb : σ i.succ.succ ≠ 1 := by
    rw [← h₁]
    exact σ.injective.ne (by fin_cases i <;> decide)
  unfold shifts
  omega

theorem shifts_injective (h₀ : σ 0 = 0) (h₁ : σ 1 = 1) : Function.Injective (shifts σ) := by
  intro i j h
  have he : σ i.succ.succ = σ j.succ.succ :=
    Fin.ext (by rw [shifts_val h₀ h₁,shifts_val h₀ h₁,h])
  simpa using σ.injective he

theorem shifts_tail (p : ℕ) (h₀ : σ 0 = 0) (h₁ : σ 1 = 1) :
    tail (rows p 1 ∘ σ) = fun i => D p (Polynomial.X^(shifts σ i+1)) := by
  funext i
  have ha : σ i.succ.succ ≠ 0 := by rw [← h₀]; exact σ.injective.ne (by simp)
  simp only [tail,Function.comp_apply,rows_nonzero p 1 ha,shifts_val h₀ h₁]
  rfl

theorem marker_forces_id (hp : 1 ≤ p) (h₀ : σ 0 = 0) (h₁ : σ 1 = 1)
    (hn : coeff (profile p (p+1)) (sweepRows (input p 0) (tail (rows p 1 ∘ σ))) ≠ 0) :
    σ = 1 := by
  let d := profile p (p+1) - increment (shifts σ) Finset.univ
  have h : profile p (p+1) = increment (shifts σ) Finset.univ + d := by
    symm
    apply add_tsub_cancel_of_le
    intro i
    rw [increment_apply,if_pos (Finset.mem_univ _),profile_val]
    have ha := shifts_val h₀ h₁ i
    omega
  rw [h,shifts_tail p h₀ h₁,tail_coeff] at hn
  obtain ⟨ha,hb⟩ := first_two p d (right_ne_zero_of_mul hn)
  have hr (i : Fin 3) : 2*p+(p+1)*i.val = shifts σ i + d i := by
    have ht := DFunLike.congr_fun h i
    rwa [profile_val,Finsupp.add_apply,increment_apply,if_pos (Finset.mem_univ _)] at ht
  have he : ∀ i : Fin 3, σ i.succ.succ = i.succ.succ := by
    have hx := hr 0
    have hy := hr 1
    norm_num at hx hy
    have hf := shifts_injective h₀ h₁
    have hxy := hf.ne (show (0:Fin 3) ≠ 1 by decide)
    have hxz := hf.ne (show (0:Fin 3) ≠ 2 by decide)
    have hyz := hf.ne (show (1:Fin 3) ≠ 2 by decide)
    intro i
    apply Fin.ext
    rw [shifts_val h₀ h₁]
    have hw := shifts_val h₀ h₁ 2
    have h₃ : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases h₃ with rfl | rfl | rfl <;> simp only [Fin.val_succ] <;> omega
  apply Equiv.ext
  intro i
  exact Fin.cases h₀ (fun j => Fin.cases h₁ he j) i

end FQHEResearch.JainA05SingleLift