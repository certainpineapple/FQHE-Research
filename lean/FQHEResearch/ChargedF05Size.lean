import FQHEResearch.ChargedF05Restore
import FQHEResearch.JainA05ProbeSpan
import FQHEResearch.JainA02OriginalSinglet

/-! Explicit (non-optimal) shell sizes for the two applications of the
particle-slice theorem. The intermediate shell absorbs the degree cost
of moving all tagged spectators beyond the fixed polar window. -/

namespace FQHEResearch.OrbitalWindow
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA05ProbeSpan
open JainA05RankStability.Exterior JainA02OriginalSinglet

variable {p k ℓ r t : ℕ}

theorem native_base (k p : ℕ) (hp : 1 ≤ p) :
    (k+3) * flux k p = base p (N k+1) := by
  have h := base_add hp (m:=N k+1) (by rw [count_eq]; omega)
  have he : (2*(k+3))^2/4 = (k+3)^2 := by
    rw [mul_pow,show 2^2 = 4 by rfl,Nat.mul_div_cancel_left _ (by decide)]
  rw [count_eq,choose_two_even,he] at h
  have hm : flux k p + 2 = p*(2*(k+3)-1)+(k+3) := Nat.sub_add_cancel (by omega)
  rw [count_eq]
  suffices (k+3)*flux k p + 2*(k+3) = base p (2*(k+3)) + 2*(k+3) from Nat.add_right_cancel this
  rw [h]
  linear_combination (k+3) * hm

theorem base_growth (hp : 2 ≤ p) (hr : 2 ≤ r) :
    base p r + r ≤ base p (r+1) := by
  have h₁ := base_add (p:=p) (by omega) hr
  have h₂ := base_add (p:=p) (m:=r+1) (by omega) (by omega)
  rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.mul_add] at h₂
  change base p (r+1) + (r+1) = p*r + p*r.choose 2 + (r+1)^2/4 at h₂
  have h₃ := Nat.mul_le_mul_right r hp
  have h₄ : r^2/4 ≤ (r+1)^2/4 := Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.le_succ r) 2)
  omega

def middle (p ℓ : ℕ) := allowance ℓ + ℓ + (p+1)*ℓ + ℓ*ℓ + ℓ + 3

def shellSize (p ℓ : ℕ) :=
  let s := N (middle p ℓ)+1
  (p+1)*s + base p s + allowance ℓ + s + 3

theorem middle_large (p ℓ : ℕ) :
    allowance ℓ + ℓ ≤ N (middle p ℓ)+1 ∧ ℓ < N (middle p ℓ)+1 := by
  unfold N middle
  omega

theorem shell_large (h : shellSize p ℓ ≤ k) :
    N (middle p ℓ)+1 < N k+1 := by
  unfold shellSize N at *
  dsimp only at h
  omega

theorem inner_size (hr : r+1 ≤ ℓ) (ht : t ≤ ℓ*ℓ) :
    (p+1)*(r+1)+(t+(r+1)-p*(r+1).choose 2+1)+2 ≤ middle p ℓ+3 := by
  have h := Nat.mul_le_mul_left (p+1) hr
  unfold middle
  omega

theorem outer_size (h : shellSize p ℓ ≤ k)
    (ht : t ≤ base p (N (middle p ℓ)+1) + allowance ℓ) :
    let s := N (middle p ℓ)+1
    (p+1)*s+(t+s-p*s.choose 2+1)+2 ≤ k+3 := by
  unfold shellSize at h
  dsimp only at h ⊢
  omega

theorem exists_layout {n m : ℕ} (h : m < n+1) :
    ∃ u, Nonempty (Layout (n+1) m (u+1)) := by
  refine ⟨n-m,⟨Fintype.equivOfCardEq ?_⟩⟩
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  omega

end FQHEResearch.OrbitalWindow
