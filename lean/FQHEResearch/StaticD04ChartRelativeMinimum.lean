import FQHEResearch.StaticD04ChartExactLocalMinimum

/-! Exact relative and full local Schur minima coincide; normalization
by the actual bare input's norm gives the physical pole energy. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03 StaticD03.Plane StaticD03.Chart StaticD04 MvPolynomial StaticD01
open scoped StaticD04
noncomputable section
variable {n l d : ℕ} {ι : Type} [Fintype ι]

theorem relative_subset_full (f : P (n+1)) :
    relativeLocalLifts l d f ⊆ fullLocalLifts l d f := by
  intro F hF
  exact ⟨hF.1.1,hF.2,fun b=>(hF.1.2 b).grade⟩

theorem uniform_com_full_to_relative (v : StaticD04.Axis (n+1)) (hv : dot v v=1)
    (hc : ∀ i j,v i=v j) {f : P (n+1)} (hf : Relative (n+1) d f)
    {F : Wave (n+1)} (hF : F∈fullLocalLifts l d f) :
    uniformCOMProject v F∈relativeLocalLifts l d f :=
  ⟨⟨uniform_com_input v hv hc hf hF.1,uniform_com_relative v hv hc hF.2.2⟩,
    uniform_com_stats v hc hF.2.1⟩

theorem uniform_com_local_le (v : StaticD04.Axis (n+1)) (hv : dot v v=1)
    (hc : ∀ i j,v i=v j) (p : ℕ) (F : Wave (n+1)) :
    localEnergy p (uniformCOMProject v F)≤localEnergy p F :=
  Finset.sum_le_sum fun e _=>uniform_com_contact_le (ne_of_lt e.property) v hv hc p F

theorem relative_full_min_eq (v : StaticD04.Axis (n+1)) (hv : dot v v=1)
    (hc : ∀ i j,v i=v j) {f : P (n+1)} (hf : Relative (n+1) d f)
    (hne : (fullLocalLifts l d f).Nonempty) (p : ℕ) :
    minimum (localEnergy p) (relativeLocalLifts l d f) =
      minimum (localEnergy p) (fullLocalLifts l d f) := by
  have hr : (relativeLocalLifts l d f).Nonempty := by
    obtain ⟨F,hF⟩:=hne
    exact ⟨uniformCOMProject v F,uniform_com_full_to_relative v hv hc hf hF⟩
  apply le_antisymm
  · apply le_minimum hne
    intro F hF
    exact (minimum_le (fun y _=>local_energy_nonneg p y)
      (uniform_com_full_to_relative v hv hc hf hF)).trans (uniform_com_local_le v hv hc p F)
  · apply le_minimum hr
    intro F hF
    exact minimum_le (fun y _=>local_energy_nonneg p y) (relative_subset_full f hF)

theorem relative_chart_minimum {f : P (n+1)} (A : Sector l d f ι)
    (hf : Relative (n+1) d f) (v : StaticD04.Axis (n+1)) (hv : dot v v=1) (hc : ∀ i j,v i=v j) :
    minimum (localEnergy (l+1))
      (relativeLocalLifts l d (localNormFactor (n+1) • f)) =
      minimum (A.localBlock.contact 0) (fixed A.localBlock.low A.input) := by
  have hrel : Relative (n+1) d (localNormFactor (n+1) • f) := by
    rw [← C_mul']
    exact hf.scale _
  have hne : (fullLocalLifts l d (localNormFactor (n+1) • f)).Nonempty := by
    rw [normalized_local_lifts_image A]
    exact ⟨_,⟨fun i=>(A.input i:ℂ),fun _ _=>rfl,rfl⟩⟩
  rw [relative_full_min_eq v hv hc hrel hne,local_chart_minimum A]

theorem local_input_norm_exact {f : P (n+1)} (A : Sector l d f ι) :
    ‖localNormFactor (n+1) • f‖^2=A.localBlock.normSq 0 := by
  classical
  have he : normalizedGuiding (l+1) A.words A.input =
      StaticD05.lowest (localNormFactor (n+1) • f) := by
    unfold normalizedGuiding
    rw [guiding_signed_low_input A]
    funext b
    by_cases hb : b=(fun _=>false)
    · subst b
      simp [Plane.pure,StaticD05.lowest,localNormFactor]
    · simp [Plane.pure,StaticD05.lowest,hb]
  have hm := normalized_guiding_mass A.basis.separated A.input
  rw [he] at hm
  unfold waveFischerMass at hm
  rw [Finset.sum_eq_single_of_mem (fun _ : Fin (n+1)=>false) (Finset.mem_univ _)] at hm
  · simpa [StaticD05.lowest,Block.normSq,StaticD03.mass,Sector.localBlock,
      StaticD03.Chart.orbitalBlock,StaticD03.Chart.block] using hm
  · intro b _ hb
    simp [StaticD05.lowest,hb]

end
end FQHEResearch.StaticD05.ChartBinding
