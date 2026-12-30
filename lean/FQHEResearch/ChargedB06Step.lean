import FQHEResearch.ChargedB06Blocks

/-! One-step triangular transformation of arbitrary Laurent-indexed
corner samples, before applying the Eq. (22) linear functional. -/

open Equiv
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA02PhysicalDelta JainPhysicalCalibration

variable {n f D : ℕ} {v : P (n+5)}

def dropSpectators (s : Fin n → ℤ) (σ : Perm (Fin n)) : Fin n → ℤ :=
  fun i => s i - (6 + ((σ i).val:ℤ))

theorem shift_blocks (r : ℕ) (a b : ℤ) (s : Fin n → ℤ) (σ : Perm (Fin n))
    (x y : Bool) :
    (fun i => target (r+1) a b s i - (assemble (σ,x,y) i).val) =
    target r (a-bit x) (b-bit y) (dropSpectators s σ) := by
  funext i
  rcases cases_six i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [target_in,target_in,assemble_in,inside_val]
    have e (x y : Bool) (j : Fin 6) : (switches x y j).val =
        ![0,1,2+bit x,3-bit x,4+bit y,5-bit y] j := by
      cases x <;> cases y <;> fin_cases j <;> rfl
    rw [e]
    fin_cases j <;> cases x <;> cases y <;> norm_num [core,bit] <;> omega
  · simp [dropSpectators]

theorem Leading.corner_step (hv : Leading f D v)
    (r : ℕ) (a b : ℤ) (s : Fin n → ℤ) :
    cornerAt (dress (n+5) (r+2) v) (r+1) s a b =
      ∑ σ : Perm (Fin n), sgn σ *
        (cornerAt (dress (n+5) (r+1) v) r (dropSpectators s σ) a b -
         cornerAt (dress (n+5) (r+1) v) r (dropSpectators s σ) (a-1) b -
         cornerAt (dress (n+5) (r+1) v) r (dropSpectators s σ) a (b-1) +
         cornerAt (dress (n+5) (r+1) v) r (dropSpectators s σ) (a-1) (b-1)) := by
  let w := dress (n+5) (r+1) v
  have he : dress (n+5) (r+2) v = Delta (n+5) * w := by
    change Delta (n+5)^(r+1) * v = Delta (n+5) * (Delta (n+5)^r * v)
    rw [pow_succ',mul_assoc]
  rw [he,cornerAt,sample_delta]
  let g := fun σ : Perm (Fin (n+6)) => sgn σ *
    sample w (fun i => target (r+1) a b s i - (σ i).val)
  have hr : ∑ t : Perm (Fin n) × Bool × Bool, g (assemble t) = ∑ σ, g σ := by
    refine Fintype.sum_of_injective assemble assemble_injective _ _ ?_ (fun _ => rfl)
    intro σ hσ
    apply mul_eq_zero_of_right
    by_contra hn
    exact hσ (assemble_range σ (hv.saturated σ hn))
  rw [← hr,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,g,sign_assemble,shift_blocks]
  simp [parity,bit,w,cornerAt]
  ring

end FQHEResearch.ChargedB06
