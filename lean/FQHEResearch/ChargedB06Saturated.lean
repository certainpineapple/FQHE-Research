import FQHEResearch.ChargedB06Frame
import FQHEResearch.ChargedB06Origin

/-! At saturation of the 2, 4 and 6 particle bounds, the only
permutations contributing to a Vandermonde step preserve every
one of the three consecutive pairs. The first pair is fixed. -/

open Equiv
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal

variable {n f D : ℕ} {v : P (n+5)} {r : ℕ} {s : Fin n → ℤ} {a b : ℤ}

def sixPrefix (n k : ℕ) (h : k ≤ 6) : Fin k ↪ Fin (n+6) :=
  (Fin.castLEEmb h).trans (inside n)

theorem Leading.cut {x : Fin (n+6) → ℤ} (h : Leading f D v)
    (hx : sample (dress (n+5) (r+1) v) x ≠ 0) (k : ℕ) (h₁ : 0 < k) (h₂ : k ≤ 6) :
    (↑(r*k.choose 2 + lower k) : ℤ) ≤
      ∑ i : Fin k, x (inside n (Fin.castLE h₂ i)) :=
  h.prefix _ hx (sixPrefix n k h₂) h₁

theorem Leading.corner_zero (h : Leading f D v) (hz : a < 0 ∨ b < 0) :
    cornerAt (dress (n+5) (r+1) v) r s a b = 0 := by
  by_contra hn
  unfold cornerAt at hn
  have h₃ := h.cut hn 3 (by decide) (by decide)
  have h₅ := h.cut hn 5 (by decide) (by decide)
  norm_num [Fin.sum_univ_succ, Fin.castLE, core, lower, Nat.choose] at h₃ h₅
  omega

def blocks (σ : Perm (Fin (n+6))) : Prop :=
  let u := fun i => (σ (inside n i)).val
  u 0 = 0 ∧ u 1 = 1 ∧ (u 2 = 2 ∧ u 3 = 3 ∨ u 2 = 3 ∧ u 3 = 2) ∧
    (u 4 = 4 ∧ u 5 = 5 ∨ u 4 = 5 ∧ u 5 = 4)

private theorem force_blocks (σ : Perm (Fin (n+6)))
    (h₀ : (σ (inside n 0)).val = 0) (h₁ : (σ (inside n 1)).val ≤ 1)
    (h₄ : (σ (inside n 1)).val + (σ (inside n 2)).val + (σ (inside n 3)).val ≤ 6)
    (h₆ : (σ (inside n 1)).val + (σ (inside n 2)).val + (σ (inside n 3)).val +
      (σ (inside n 4)).val + (σ (inside n 5)).val ≤ 15) :
    blocks σ := by
  let u := fun i => (σ (inside n i)).val
  have hi : Function.Injective u := Fin.val_injective.comp (σ.injective.comp (inside n).injective)
  have hn : ∀ i j : Fin 6, i ≠ j → u i ≠ u j := fun _ _ h => mt (@hi _ _) h
  change u 0 = 0 at h₀
  change u 1 ≤ 1 at h₁
  change u 1 + u 2 + u 3 ≤ 6 at h₄
  change u 1 + u 2 + u 3 + u 4 + u 5 ≤ 15 at h₆
  have e₁ : u 1 = 1 := by have := hn 0 1 (by decide); omega
  have h₂ : ∀ i : Fin 6, 2 ≤ i.val → 2 ≤ u i := by
    intro i hy
    have := hn 0 i (by omega)
    have := hn 1 i (by omega)
    omega
  have e₂ : u 2 = 2 ∧ u 3 = 3 ∨ u 2 = 3 ∧ u 3 = 2 := by
    have := hn 2 3 (by decide)
    have := h₂ 2 (by decide)
    have := h₂ 3 (by decide)
    omega
  have hb : ∀ i : Fin 6, 4 ≤ i.val → 4 ≤ u i := by
    intro i hy
    have := h₂ i (by omega)
    have := hn 2 i (by omega)
    have := hn 3 i (by omega)
    omega
  refine ⟨h₀,e₁,e₂,?_⟩
  change u 4 = 4 ∧ u 5 = 5 ∨ u 4 = 5 ∧ u 5 = 4
  have := hn 4 5 (by decide)
  have := hb 4 (by decide)
  have := hb 5 (by decide)
  omega

theorem Leading.saturated (h : Leading f D v) (σ : Perm (Fin (n+6)))
    (hx : sample (dress (n+5) (r+1) v)
      (fun i => target (r+1) a b s i - (σ i).val) ≠ 0) : blocks σ := by
  have h₀ := sample_nonneg hx (inside n 0)
  have h₂ := h.cut hx 2 (by decide) (by decide)
  have h₄ := h.cut hx 4 (by decide) (by decide)
  have h₆ := h.cut hx 6 (by decide) (by decide)
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    target_in,add_zero] at h₀ h₂ h₄ h₆
  let u := fun i => ((σ (inside n i)).val:ℤ)
  change 0 ≤ 0 - u 0 at h₀
  change (↑(r*1+0):ℤ) ≤ 0-u 0 + ((↑(r+1:ℕ):ℤ)-u 1) at h₂
  let w := fun i => core (r+1) a b i - u i
  change (↑(r*6+6):ℤ) ≤ w 0 + (w 1 + (w 2 + w 3)) at h₄
  change (↑(r*15+18):ℤ) ≤ w 0 + (w 1 + (w 2 + (w 3 + (w 4 + w 5)))) at h₆
  have ew0 : w 0 = 0-u 0 := rfl
  have ew1 : w 1 = (↑(r+1:ℕ):ℤ)-u 1 := rfl
  have ew2 : w 2 = 2*(↑(r+1:ℕ):ℤ)+2+a-u 2 := rfl
  have ew3 : w 3 = 3*(↑(r+1:ℕ):ℤ)+4-a-u 3 := rfl
  have ew4 : w 4 = 4*(↑(r+1:ℕ):ℤ)+5+b-u 4 := rfl
  have ew5 : w 5 = 5*(↑(r+1:ℕ):ℤ)+7-b-u 5 := rfl
  simp only [ew0,ew1,ew2,ew3,ew4,ew5] at h₄ h₆
  unfold u at h₀ h₂ h₄ h₆
  apply force_blocks <;> omega

end FQHEResearch.ChargedB06
