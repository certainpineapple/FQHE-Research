import FQHEResearch.ChargedB06Observe

/-! With two spectators, the remaining alternant is a first
difference. Extension by zero to negative exponents makes its
injectivity immediate, including at the boundary of the flux box. -/

open Equiv
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal

variable {n f D : ℕ} {v : P (n+5)}

private theorem sum_two (u : Perm (Fin 2) → ℂ) :
    ∑ σ, sgn σ * u σ = u 1 - u (swap 0 1) := by
  have hn : (1 : Perm (Fin 2)) ≠ swap 0 1 := by
    intro h
    have he := DFunLike.congr_fun h 0
    simp at he
  have he : (Finset.univ : Finset (Perm (Fin 2))) = {1,swap 0 1} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hn,Fintype.card_perm,Fintype.card_fin]
    rfl
  rw [he,Finset.sum_pair hn]
  simp [sgn,Perm.sign_swap (show (0:Fin 2) ≠ 1 by decide),sub_eq_add_neg]

private theorem inject_two (u : (Fin 2 → ℤ) → ℂ) (hu : ∀ s, s 0 < 0 → u s = 0)
    (h : ∀ s, ∑ σ : Perm (Fin 2), sgn σ * u (dropSpectators s σ) = 0) :
    ∀ s, u s = 0 := by
  suffices aux : ∀ k : ℕ, ∀ s, s 0 < (k:ℤ) → u s = 0 by
    exact fun s => aux ((s 0).toNat+1) s (by omega)
  intro k
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    intro s hs
    let t : Fin 2 → ℤ := fun i => s i + (6+i.val:ℤ)
    have he : dropSpectators t 1 = s := by funext i; simp [dropSpectators,t]
    have hh := h t
    rw [sum_two,he,sub_eq_zero] at hh
    rw [hh]
    apply ih
    norm_num [dropSpectators,t]
    omega

theorem undo_spectators (hn : n = 1 ∨ n = 2) (u : (Fin n → ℤ) → ℂ)
    (hu : ∀ s i, s i < 0 → u s = 0) :
    (∀ s, ∑ σ : Perm (Fin n), sgn σ * u (dropSpectators s σ) = 0) ↔ ∀ s, u s = 0 := by
  refine ⟨fun h => ?_,fun h s => by simp [h]⟩
  rcases hn with rfl | rfl
  · intro s
    let t : Fin 1 → ℤ := fun i => s i + (6+i.val:ℤ)
    have he : dropSpectators t 1 = s := by funext i; simp [dropSpectators,t]
    have hh := h t
    rw [Fintype.sum_unique] at hh
    have hd : (default : Perm (Fin 1)) = 1 := Subsingleton.elim _ _
    simpa [hd,he,sgn] using hh
  · exact inject_two u (fun s => hu s 0) h

theorem Leading.peel (hv : Leading f D v) (hn : n = 1 ∨ n = 2) (p t : ℂ) (r : ℕ) :
    (∀ s, observe p t r (dress (n+5) (r+1) v) s = 0) ↔
      ∀ s, observe p (t+r) 0 v s = 0 := by
  induction r generalizing t with
  | zero =>
    have he : dress (n+5) (0+1) v = v := by
      change JainA02PhysicalDelta.Delta (n+5)^0 * v = v
      rw [pow_zero,one_mul]
    simp [he]
  | succ r ih =>
    simp_rw [hv.observe_step]
    rw [undo_spectators hn _ (negative_observe _ _ _ _),ih]
    rw [Nat.cast_succ,show t+1+(r:ℂ)=t+(r+1:ℂ) by ring]

end FQHEResearch.ChargedB06
