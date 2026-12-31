import FQHEResearch.ChargedF05Positive
import FQHEResearch.ChargedF06CandidateEval

/-! W.G. The two distinguished pairs have coordinates (0,0,1,1).
One element from each pair can occupy the second Vandermonde block. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal OrderJump

variable {n : ℕ}

def paired (x : Fin (n+1) → ℝ) (i : Fin (n+5)) :=
  if h : 4 ≤ i.val then x ⟨i.val-4,by omega⟩ else if i.val < 2 then 0 else 1

theorem paired_inj {x : Fin (n+1) → ℝ} (hx : x ∈ chamber (n+1))
    {i j : Fin (n+5)} (hi : i.val ≠ 1) (hi' : i.val ≠ 3)
    (hj : j.val ≠ 1) (hj' : j.val ≠ 3) (h : paired x i = paired x j) : i = j := by
  apply Fin.ext
  unfold paired at h
  split_ifs at h
  · have := congrArg Fin.val (hx.2.injective h)
    simp only at this
    omega
  · exact ((hx.1 _).1.ne' h).elim
  · exact ((hx.1 _).2.ne h).elim
  · exact ((hx.1 _).1.ne h).elim
  · omega
  · exact (zero_ne_one h).elim
  · exact ((hx.1 _).2.ne' h).elim
  · exact (one_ne_zero h).elim
  · omega

theorem good_split (n : ℕ) : ∃ σ : Perm (Fin (n+5)),
    ∀ i : Fin 2, (σ (Fin.natAdd (n+3) i)).val = 1+2*i.val := by
  let a := Fin.natAdd (n+3) (0 : Fin 2)
  let b := Fin.natAdd (n+3) (1 : Fin 2)
  let u : Fin (n+5) := ⟨1,by omega⟩
  let v : Fin (n+5) := ⟨3,by omega⟩
  have ha : a.val = n+3 := rfl
  have hb : b.val = n+3+1 := rfl
  have hu : u.val = 1 := rfl
  have hv : v.val = 3 := rfl
  refine ⟨swap b v * swap a u,?_⟩
  intro i
  fin_cases i
  · change (swap b v (swap a u a)).val = 1
    rw [swap_apply_left,swap_apply_of_ne_of_ne (by omega) (by omega)]
  · change (swap b v (swap a u b)).val = 3
    rw [swap_apply_of_ne_of_ne (show b ≠ a by omega) (show b ≠ u by omega),swap_apply_left]

theorem good_seed {x : Fin (n+1) → ℝ} (hx : x ∈ chamber (n+1)) :
    ∃ σ : Perm (Fin (n+5)), 0 < realSeed (n+2) (paired x ∘ σ) := by
  obtain ⟨σ,hσ⟩ := good_split n
  have hX (i : Fin (n+3)) (j : Fin 2) :
      (σ (Fin.castAdd 2 i)).val ≠ 1+2*j.val := by
    rw [← hσ]
    intro h
    have he := congrArg Fin.val (σ.injective (Fin.ext h))
    change i.val = n+3+j.val at he
    omega
  refine ⟨σ,mul_pos ((by decide : Even 2).pow_pos (realDelta_ne _ ?_))
    ((even_two_mul (n+2)).pow_pos (realDelta_ne _ ?_))⟩
  · intro i j h
    exact Fin.castAdd_injective _ _ (σ.injective
      (paired_inj hx (hX i 0) (hX i 1) (hX j 0) (hX j 1) h))
  · intro i j h
    simp only [Function.comp_apply,paired,hσ] at h
    fin_cases i <;> fin_cases j <;> norm_num at *

end FQHEResearch.OrbitalWindow
