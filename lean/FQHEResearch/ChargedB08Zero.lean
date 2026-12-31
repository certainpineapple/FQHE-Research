import FQHEResearch.ChargedB08Low
import FQHEResearch.ChargedB08Filtration
import FQHEResearch.ChargedB08Truncate
import FQHEResearch.ChargedB05Flux
import FQHEResearch.ChargedF03Kernel

/-! X.1. The ordinary step is exactly the B01 sphere image.
All special-row bounds are on the preimages, before imposing flux
on the sum or intersecting with the physical zero modes. -/

namespace FQHEResearch.Promotion
open ManyHoles JainA05LocalRows JainA02FluxBasis Exciton

variable {p m k s h a : ℕ}

theorem truncate_mem (R : Fin (k+1) → Promotion.Op) (S : Finset (Fin (k+1)))
    (ha : S.card ≤ a) (hR : ∀ i ∉ S, R i ∈ Shell p m k) :
    truncate k (p*k+m) (localDet p R) ∈ F p k m a := by
  rw [truncate_localDet]
  exact slater_mem _ S ha (fun i hi => action_mem (hR i hi))

theorem F_zero (hp : 1 ≤ p) (hm : m+4 ≤ k+1) : F p k m 0 = ordinary p m k := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨W,S,hS,hW,rfl⟩
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    have hw (i) : ∃ R : Promotion.Op, R ∈ Shell p m k ∧ action (p*k) m R = W i :=
      band_le_action (p*k) m (hW i (by simp))
    choose R hR heq using hw
    rw [← funext heq,← truncate_localDet]
    have hv := ordinary_mem hp hm R hR
    rwa [truncate_eq (ordinary_flux hp hm hv)]
  · apply ordinary_le hp hm
    intro R hR
    rw [← truncate_eq (ordinary_flux hp hm (ordinary_mem hp hm R hR))]
    exact truncate_mem R ∅ (by simp) (fun i _ => hR i)

theorem ordinary_eq (s h p : ℕ) : ordinary p (mu s h) (q s h) = CF s h p := by
  let z := ((((p*q s h+mu s h:ℕ):ℂ)+2)^(q s h+1))⁻¹
  have hn : z ≠ 0 := inv_ne_zero (pow_ne_zero _ (by
    exact_mod_cast (show p*q s h+mu s h+2 ≠ 0 by omega)))
  let L := chargedPowerLiteralProjection p (mu s h) (q s h)
  change LinearMap.range L = LinearMap.range (z • L)
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ((LinearMap.range (z • L)).smul_mem_iff hn).mp ⟨x,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact (LinearMap.range L).smul_mem z ⟨x,rfl⟩

noncomputable def level (s h p a : ℕ) := Z s h p ⊓ F p (q s h) (mu s h) a

theorem level_mono {a b : ℕ} (ha : a ≤ b) :
    level s h p a ≤ level s h p b := inf_le_inf_left _ (F_mono ha)

theorem level_le (s h p a : ℕ) : level s h p a ≤ Z s h p := inf_le_left

theorem level_zero (s h : ℕ) (hp : 1 ≤ p) : level s h p 0 = CF s h p := by
  rw [level,F_zero hp (by unfold mu q; omega),ordinary_eq,inf_eq_right.mpr (CF_le_Z s h p hp)]

theorem level_mem {f : State (q s h)} : f ∈ level s h p a ↔
    ∃ d : ℕ, f ∈ Z s h p ⊓ cut p (q s h) (mu s h) a (d+1) := by
  constructor
  · intro hf
    exact ⟨p*q s h,by rw [cut_full (Nat.le_succ _)]; exact hf⟩
  · rintro ⟨d,hz,hf⟩
    exact ⟨hz,cut_le hf⟩

end FQHEResearch.Promotion
