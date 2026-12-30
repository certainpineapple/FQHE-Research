import FQHEResearch.StaticD03TKBasis

namespace FQHEResearch.StaticD03.TK

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem south_basis : Chart.Basis 1 1 southWord := by
  constructor
  · simp_rw [weight₂]
    decide +kernel
  · apply separated_of_list _ _ _ listing₂
    decide +kernel
  · intro w hw
    have hi := no_repeat _ hw
    have hb (i) : (w i).2 ≤ 6 := by have := Chart.orbital_bound hw.1 i; omega
    obtain ⟨a,ha⟩ := toOrb_surj _ (hb 0)
    obtain ⟨b,hd⟩ := toOrb_surj _ (hb 1)
    have hab : a ≠ b := fun h => (by decide : (0:Fin 2) ≠ 1)
      (hi (ha.symm.trans ((congrArg toOrb h).trans hd)))
    obtain ⟨j,k,hjk⟩ := cover₂ a b hab (by rw [ha,hd]; exact (weight₂ w).mp hw.1)
    refine ⟨j,perm₂ k,funext fun t => (hjk t).trans ?_⟩
    fin_cases t <;> simp [code₂, ha, hd]

theorem north_basis : Chart.Basis 1 3 northWord := by
  constructor
  · simp_rw [weight₃]
    decide +kernel
  · apply separated_of_list _ _ _ listing₃
    decide +kernel
  · intro w hw
    have hi := no_repeat _ hw
    have hb (i) : (w i).2 ≤ 6 := by have := Chart.orbital_bound hw.1 i; omega
    obtain ⟨a,ha⟩ := toOrb_surj _ (hb 0)
    obtain ⟨b,hb'⟩ := toOrb_surj _ (hb 1)
    obtain ⟨c,hc⟩ := toOrb_surj _ (hb 2)
    have hn {i j : Fin 3} {a b : Fin 14} (h : i ≠ j) (h₁ : toOrb a = w i)
        (h₂ : toOrb b = w j) : a ≠ b :=
      fun H => h (hi (h₁.symm.trans ((congrArg toOrb H).trans h₂)))
    obtain ⟨j,k,hjk⟩ := cover₃ a b c (hn (by decide) ha hb') (hn (by decide) ha hc)
      (hn (by decide) hb' hc) (by rw [ha,hb',hc]; exact (weight₃ w).mp hw.1)
    refine ⟨j,perm₃ k,funext fun t => (hjk t).trans ?_⟩
    fin_cases t <;> simp [code₃, ha, hb', hc]

theorem south_low : Chart.lowest southWord = {0} := by
  ext i
  exact (show ∀ j, (∀ k, (southWord j k).1 = false) ↔ j = 0 by decide +kernel) i

theorem north_low : Chart.lowest northWord = {0} := by
  ext i
  exact (show ∀ j, (∀ k, (northWord j k).1 = false) ↔ j = 0 by decide +kernel) i

end FQHEResearch.StaticD03.TK