import FQHEResearch.ChargedB08Family
import FQHEResearch.ChargedB08Ranks

/-! A finite-size strengthening of X.12 for r = 1. All s copies
survive modulo the two-level image. They are obtained by applying
successive physical lowerings to the single insertion at infinity. -/

namespace FQHEResearch.Promotion
open ManyHoles

variable {p s h : ℕ}

theorem family_le (s : ℕ) (hp : 1 ≤ p) (hh : 1 ≤ h) :
    LinearMap.range (family p (mu s h) (q s h) s) ≤ level s h p 1 := by
  rintro _ ⟨⟨x,y⟩,rfl⟩
  apply Submodule.add_mem
  · apply level_mono (Nat.zero_le 1)
    rw [level_zero s h hp,← ordinary_eq]
    exact ⟨x,rfl⟩
  · apply Submodule.sum_mem
    intro j _
    apply Submodule.sum_mem
    intro S _
    apply Submodule.smul_mem
    have hm : mu s h+4 ≤ q s h+1 := by unfold mu q; omega
    have hm' : 1 ≤ mu s h := by unfold mu; omega
    have ht := tail_in (p*q s h) S
    exact ⟨W_le_Z s h p hp ⟨tower_U _ _ _ _,tower_flux hp hm hm' ht _⟩,
      tower_mem hp hm hm' ht _⟩

theorem tail_card (s : ℕ) (hh : 1 ≤ h) :
    Fintype.card (Index (mu s h) (q s h)) = (N s h + h - 2).choose (h-1) := by
  rw [chargedWedgeIndex_card,show 2*(mu s h+1) = N s h+h-2 by unfold mu N q; omega]
  simpa only [show N s h+h-2-(h-1) = q s h by unfold N q; omega] using
    Nat.choose_symm (by unfold N q; omega : h-1 ≤ N s h+h-2)

theorem family_rank (s : ℕ) (hp : 1 ≤ p) (hh : 1 ≤ h) :
    Module.finrank ℂ (LinearMap.range (family p (mu s h) (q s h) s)) =
      cfCount s h + term s h 1 := by
  rw [← (LinearEquiv.ofInjective _ (family_injective (n:=s) (q:=q s h) (m:=mu s h) hp (by unfold mu q; omega))).finrank_eq,
    Module.finrank_prod,chargedLiteralExterior_finrank,Module.finrank_pi_fintype]
  have hc : (2*(mu s h+2)).choose (q s h+1) = cfCount s h := by
    rw [show 2*(mu s h+2) = N s h+h by unfold mu N q; omega,cfCount]
    simpa [N] using Nat.choose_symm (by omega : h ≤ N s h+h)
  simp [hc,Module.finrank_pi,tail_card s hh,term,symCount]

theorem first_bound (s : ℕ) (hp : 1 ≤ p) (hh : 1 ≤ h) :
    term s h 1 ≤ increment s h p 1 := by
  letI := level_finite s h p 1
  have hv := Submodule.finrank_mono (family_le s hp hh)
  rw [family_rank s hp hh] at hv
  change _ ≤ dimension s h p 1 at hv
  have he : dimension s h p 0 = cfCount s h := increment_zero s h hp
  rw [increment,he]
  exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hv)

theorem first_strict (hs : 1 ≤ s) (hp : 1 ≤ p) (hh : 1 ≤ h) :
    level s h p 0 < level s h p 1 := by
  apply strict_step
  refine lt_of_lt_of_le ?_ (first_bound s hp hh)
  simp only [term,symCount,Nat.add_sub_cancel,Nat.choose_one_right]
  exact Nat.mul_pos hs (Nat.choose_pos (by unfold N q; omega))

end FQHEResearch.Promotion
