import FQHEResearch.LaughlinE05Final

namespace FQHEResearch.LaughlinE05
noncomputable section

def priorSpace (a m L : ℕ) (hm : m+1=2*r) : Submodule ℝ (State (a+1) L) :=
  ⨅ t : ℕ, (windowSupport a m L hm).comap (contract a L t)

theorem consequences_annihilator (ha : 0 < a) (hm : m+1=2*r) :
    consequences r L (a+1) = (priorSpace a m L hm).dualAnnihilator := by
  ext F
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨p,hp,rfl⟩ x hx
    apply (previous_tests ha hm x).mp _ _ hp
    simpa only [priorSpace,Submodule.mem_iInf,Submodule.mem_comap] using hx
  · intro h
    refine @detect_submodule (State (a+1) L) _ _ (finite_states _ _) _ _ ?_
    intro x hx
    apply h x
    simp only [priorSpace,Submodule.mem_iInf,Submodule.mem_comap]
    rw [previous_tests ha hm]
    intro p hp
    exact hx _ ⟨p,hp,rfl⟩

theorem relations_annihilator (ha : 0 < a) (hm : m+1=2*r) :
    (((relations a r (L+1)).restrictScalars ℝ).map (theta a L)) =
      (windowSupport a m L hm).dualAnnihilator := by
  ext F
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (theta_annihilates ha hm p).mpr hp
  · intro h
    obtain ⟨p,rfl⟩ := theta_surjective a L F
    exact ⟨p,(theta_annihilates ha hm p).mp h,rfl⟩

theorem new_conditions_quotient (hr : 0 < r) (hm : m+1=2*r) :
    actualNew r L =
      ((windowSupport r m L hm).dualAnnihilator).map (consequences r L r).mkQ := by
  unfold actualNew conditionClass
  rw [← relations_annihilator hr hm,Submodule.map_comp]

end
end FQHEResearch.LaughlinE05
