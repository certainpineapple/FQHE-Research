import FQHEResearch.ChargedB09PureScreenRank

/-! Final finite-dimensional assembly. Every multiplicity is tied either
to the original physical rank screen or to the exact B06 full/ordinary
kernel. Depth three needs only a pure-shell lower bound; no equality
between its conjugate-depth and pure-shell spaces is presumed. -/
namespace FQHEResearch.ChargedB09
open Module Electronic Promotion ChargedB06
open Exciton (polynomial polynomial_injective)
noncomputable section

theorem shellCut_depth_mono {d e : ℕ} (h : d≤e) :
    shellCut 1 d ≤ shellCut 1 e := by
  apply Submodule.span_le.mpr
  rintro _ ⟨L,I,S,hS,hL,hI,rfl⟩
  apply Submodule.subset_span
  refine ⟨L,I,S,hS,fun i => (hL i).trans ?_,hI,rfl⟩
  split <;> omega

theorem ordinary_le_shell2 : Exciton.ordinary 2 3 7 ≤ shellCut 1 2 := by
  rw [← F_zero (p:=2) (m:=3) (k:=7) (by decide) (by decide),
    ← cut_full (p:=2) (q:=7) (m:=3) (a:=0) (d:=14) (by decide),
    shellCut_eq_cut 1 2 (by decide)]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,S,hS,hw,rfl⟩
  have hs : S=∅ := Finset.card_eq_zero.mp (by omega)
  subst S
  exact Submodule.subset_span ⟨w,∅,by simp,by simpa using hw,rfl⟩

theorem ordinaryPhysical_le {W : Submodule ℂ (Promotion.State 7)}
    (hW : Exciton.ordinary 2 3 7 ≤ W) : Shell.cf 2 ≤ jointPhysical W := by
  intro y hy
  have h0 := Shell.cf_le (p:=2) (g:=fun _ => 1) (g6:=1)
    (by decide) (fun _ _ _ => zero_lt_one) zero_lt_one hy
  exact ⟨h0,hW hy⟩

theorem jointPeak_mono {W V : Submodule ℂ (Promotion.State 7)} (h : W≤V) (l : ℕ) :
    finrank ℂ (jointPeak W l) ≤ finrank ℂ (jointPeak V l) := by
  rw [← jointPeak_rank,← jointPeak_rank]
  exact Submodule.finrank_mono (inf_le_inf_right _ (inf_le_inf_left _ (Submodule.comap_mono h)))

theorem jointPeak_ordinary_lower {W : Submodule ℂ (Promotion.State 7)}
    (hW : Exciton.ordinary 2 3 7 ≤ W) (l : ℕ) (hl : l≤4) :
    Shell.twoLevel l ≤ finrank ℂ (jointPeak W l) := by
  rw [← cf_spins (p:=2) (by decide) l hl,← jointPeak_rank]
  exact Submodule.finrank_mono (inf_le_inf_right _ (ordinaryPhysical_le hW))

theorem jointPeak_full_upper (W : Submodule ℂ (Promotion.State 7)) (l : ℕ) (hl : l≤4) :
    finrank ℂ (jointPeak W l) ≤ finrank ℂ (ChargedB06.sector 8 10 (40-l) 2) := by
  rw [← jointPeak_rank,← eight_spin (p:=2) (g:=fun _ => 1) (g6:=1)
    (by decide) (fun _ _ _ => zero_lt_one) zero_lt_one l hl]
  exact Submodule.finrank_mono (inf_le_inf_right _ inf_le_left)

theorem shellPeak_high {d : ℕ} (hd : 2≤d) :
    finrank ℂ (jointPeak (shellCut 1 d) 4)=2 ∧
    finrank ℂ (jointPeak (shellCut 1 d) 3)=1 := by
  have hW := ordinary_le_shell2.trans (shellCut_depth_mono hd)
  have h4 := jointPeak_ordinary_lower hW 4 (by decide)
  have h3 := jointPeak_ordinary_lower hW 3 (by decide)
  have u4 := jointPeak_full_upper (shellCut 1 d) 4 (by decide)
  have u3 := jointPeak_full_upper (shellCut 1 d) 3 (by decide)
  rw [Shell.two_level_spins.1] at h4
  rw [Shell.two_level_spins.2.1] at h3
  rw [(eight_multiplicities 2 (by decide)).1] at u4
  rw [(eight_multiplicities 2 (by decide)).2.1] at u3
  exact ⟨le_antisymm u4 h4,le_antisymm u3 h3⟩

theorem shellPeak_depth2 :
    finrank ℂ (jointPeak (shellCut 1 2) 0)=3 ∧
    finrank ℂ (jointPeak (shellCut 1 2) 1)=2 ∧
    finrank ℂ (jointPeak (shellCut 1 2) 2)=4 := by
  rw [shellCut_eq_cut 1 2 (by decide)]
  exact ⟨physical_singlet_depth2,physical_spinOne_depth2,physical_spinTwo_depth2⟩

theorem depth2_dimension_exact : finrank ℂ (stage 1 2)=54 := by
  have hw := jointPhysical_window (shellCut 1 2) (shellPhysical_invariant 2 (by decide) (by decide))
  rw [(shellPeak_high (d:=2) (by decide)).1,(shellPeak_high (d:=2) (by decide)).2,
    shellPeak_depth2.1,shellPeak_depth2.2.1,shellPeak_depth2.2.2] at hw
  unfold stage
  rw [← shellCut_eq_cut 1 2 (by decide)]
  exact hw.trans (by decide)

theorem unrestricted_single_dimension_upper : finrank ℂ (unrestricted 1)≤59 := by
  change finrank ℂ (full ⊓ F 2 7 3 1 : Submodule ℂ (Promotion.State 7))≤59
  rw [← shellCut14_eq_unrestricted 1,
    jointPhysical_window _ (shellPhysical_invariant 14 (by decide) (by decide)),
    (shellPeak_high (d:=14) (by decide)).1,(shellPeak_high (d:=14) (by decide)).2]
  have h0 : finrank ℂ (jointPeak (shellCut 1 14) 0)=3 := by
    rw [shellCut14_eq_unrestricted]
    exact physical_singlet_unrestricted
  have h1 := jointPeak_full_upper (shellCut 1 14) 1 (by decide)
  have h2 := jointPeak_full_upper (shellCut 1 14) 2 (by decide)
  rw [(eight_multiplicities 2 (by decide)).2.2.2.1] at h1
  rw [(eight_multiplicities 2 (by decide)).2.2.1] at h2
  omega

theorem pure_shell3_dimension_lower :
    59 ≤ finrank ℂ (full ⊓ shellCut 1 3 : Submodule ℂ (Promotion.State 7)) := by
  rw [jointPhysical_window _ (shellPhysical_invariant 3 (by decide) (by decide)),
    (shellPeak_high (d:=3) (by decide)).1,(shellPeak_high (d:=3) (by decide)).2]
  have h0 := jointPeak_mono (shellCut_depth_mono (by decide : 2≤3)) 0
  have h1 := jointPeak_mono (shellCut_depth_mono (by decide : 2≤3)) 1
  rw [shellPeak_depth2.1] at h0
  rw [shellPeak_depth2.2.1] at h1
  have h2 := shellPeak_rank3_lower spinTwo two_exact spinTwo_bounded (by decide)
  rw [spin_two_ranks.2] at h2
  change 5 ≤ finrank ℂ (jointPeak (shellCut 1 3) 2) at h2
  omega

private theorem rank_mono_under_finite {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀]
    (U V W : Submodule ℂ V₀) (hUV : U≤V) (hVW : V≤W)
    (hW : FiniteDimensional ℂ W) : finrank ℂ U ≤ finrank ℂ V := by
  letI := hW
  letI : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hVW
  exact Submodule.finrank_mono hUV

theorem single_dimensions_exact :
    finrank ℂ (stage 1 3)=59 ∧ finrank ℂ (unrestricted 1)=59 := by
  letI := Z_finite 1 2 2
  have hsub : full ⊓ shellCut 1 3 ≤ stage 1 3 := by
    unfold stage
    exact inf_le_inf_left full (shellCut_le_cut 1 3 (by decide))
  have h0 : 59 ≤ finrank ℂ (stage 1 3) :=
    pure_shell3_dimension_lower.trans (rank_mono_under_finite
      (full ⊓ shellCut 1 3) (stage 1 3) full hsub
      (by unfold stage; exact inf_le_left) (Z_finite 1 2 2))
  have h1 : finrank ℂ (stage 1 3) ≤ finrank ℂ (unrestricted 1) :=
    rank_mono_under_finite (stage 1 3) (unrestricted 1) full
      (stage_le 1 3) (level_le 1 2 2 1) (Z_finite 1 2 2)
  exact ⟨le_antisymm (h1.trans unrestricted_single_dimension_upper) h0,
    le_antisymm unrestricted_single_dimension_upper (h0.trans h1)⟩

theorem double_unrestricted_eq_full : unrestricted 2 = full := by
  letI := Z_finite 1 2 2
  letI := level_finite 1 2 2 2
  letI : FiniteDimensional ℂ physicalSingletUnrestricted :=
    Submodule.finiteDimensional_of_le (S₂:=full) inf_le_left
  have hle : unrestricted 1 ≤ unrestricted 2 := level_mono (by decide)
  have hnot : ¬ unrestricted 2 ≤ unrestricted 1 := by
    intro h
    have hs : physicalSingletTwo2 ≤ physicalSingletUnrestricted := by
      intro x hx
      have h2 : x ∈ unrestricted 2 := stage_le 2 2 ⟨hx.1,hx.2.2⟩
      exact ⟨hx.1,hx.2.1,(h h2).2⟩
    have hr := Submodule.finrank_mono hs
    rw [physical_singlet_double2,physical_singlet_unrestricted] at hr
    omega
  have hlt : unrestricted 1 < unrestricted 2 := lt_of_le_not_le hle hnot
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [single_dimensions_exact.2] at hr
  change 59 < finrank ℂ (unrestricted 2) at hr
  apply Submodule.eq_of_le_of_finrank_eq (level_le 1 2 2 2)
  rw [dimension_full]
  change finrank ℂ (unrestricted 2) = 60
  have hb := Submodule.finrank_mono (level_le 1 2 2 2)
  rw [dimension_full] at hb
  change finrank ℂ (unrestricted 2) ≤ 60 at hb
  omega

end
end FQHEResearch.ChargedB09
