import FQHEResearch.PairedH03Crossing

/-! A double-pair restriction of a minimal six-particle term contains
the whole a-channel polynomial of (V.4), including the eighth power. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal PairedH01
variable {N a c : ℕ} {e : Fin (N+1) ≃ PairVar a c} {ρ : Fin (N+1) → Fin (N+1)}
  {r : Sites N}

theorem only_A (h : TwoPairs r ρ) (hc : (cluster r ∩ LeftGroup e).card = 2) :
    channelA (X (r 0)) (X (r 2)) (X (r 4)) (X (r 5)) ∣ rename ρ (core e) := by
  by_cases hn : rename ρ (core e) = 0
  · rw [hn]; exact dvd_zero _
  obtain ⟨⟨i,hi,ei⟩,j,hj,ej⟩ := pair_sites hn (by decide) h.w₀ h.w₁
  obtain ⟨⟨k,hk,ek⟩,l,hl,el⟩ := pair_sites hn (by decide) h.v₀ h.v₁
  have hik : i ≠ k := fun he => r.injective.ne (by decide : (0:Fin 6) ≠ 2)
    (ei.symm.trans ((congrArg ρ he).trans ek))
  have hs : ({i,k} : Finset _) = cluster r ∩ LeftGroup e := by
    refine eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hk⟩) ?_
    simp [hc,hik]
  have hfree (d : Fin 6) (hd : ρ (r d) = r d) (h₀ : d ≠ 0) (h₂ : d ≠ 2) :
      r d ∈ (LeftGroup e)ᶜ := by
    apply mem_compl.mpr
    intro hmem
    have ht := mem_inter.mpr (show r d ∈ cluster r ∧ r d ∈ LeftGroup e from ⟨site_mem _ _,hmem⟩)
    rw [← hs,mem_insert,mem_singleton] at ht
    rcases ht with ht | ht
    · exact h₀ (r.injective (hd.symm.trans ((congrArg ρ ht).trans ei)))
    · exact h₂ (r.injective (hd.symm.trans ((congrArg ρ ht).trans ek)))
  have ne {u v} {d f : Fin 6} (hu : ρ u = r d) (hv : ρ v = r f) (hd : d ≠ f) :
      u ≠ v := fun he => hd (r.injective (hu.symm.trans ((congrArg ρ he).trans hv)))
  have hR := four_divides hj hl (hfree 4 h.x (by decide) (by decide))
    (hfree 5 h.y (by decide) (by decide)) (ne ej el (by decide)) (ne ej h.x (by decide))
    (ne ej h.y (by decide)) (ne el h.x (by decide)) (ne el h.y (by decide))
    (ne h.x h.y (by decide))
  have hL := squareDelta_dvd _ (mem_inter.mp hi).2 (mem_inter.mp hk).2 hik
  have hd := map_dvd (rename (R:=ℂ) ρ) (mul_dvd_mul (pow_dvd_pow_of_dvd hL 3) hR)
  simp only [map_mul,map_pow,map_sub,rename_X,ei,ej,ek,el,h.x,h.y] at hd
  unfold core
  rw [map_mul,map_pow]
  refine dvd_trans (dvd_of_eq ?_) hd
  unfold channelA
  rw [show (8:ℕ) = 2*3+2 by decide,pow_add,pow_mul,sub_sq_comm (X (r 0)) (X (r 2))]
  simp only [mul_assoc]

end FQHEResearch.PairedH03
