import FQHEResearch.ChargedB05Spectator
import FQHEResearch.JainA05RankStabilitySliceLemma
import FQHEResearch.JainA05Eigenspace

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows MvPolynomial JainA05RankStability.Exterior JainA05Detector
open JainA02FluxBasis JainA02PhysicalAdjoint JainA01SpectatorLadders JainA01SpectatorTensor
open JainA01LocalRieszDirection JainA02PhysicalHilbert JainA01OriginalHamiltonian
open JainA02OriginalEq13 JainA05Alternant JainA05Eigenspace

/-! The six-body coefficient test on U follows from the actual §11
slice lemma. Only one large closed shell (depending on p) is needed. -/

variable {k q p M : ℕ}

noncomputable def ell (p : ℕ) : P 5 →ₗ[ℂ] ℂ :=
  ∑ z : Bool × Bool, ellWeight p z • lcoeff ℂ (label16 p z.1 z.2)

theorem ell_val (p : ℕ) (f : P 5) :
    ell p f = ∑ z : Bool × Bool, ellWeight p z * coeff (label16 p z.1 z.2) f := by
  simp only [ell,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

theorem ell_grade (hp : 1 ≤ p) (f : P 5) :
    ell p (homogeneousComponent (sixCut p) f) = ell p f := by
  rw [ell_val,ell_val]
  apply Finset.sum_congr rfl
  intro z _
  rw [coeff_homogeneousComponent,degree_eq_sum,label16_degree p hp,if_pos rfl]

theorem ell_physical (p : ℕ) (f : FluxSpace 5 M) :
    ellLocal p M (physicalEquiv 5 M f) = ell p f.val := by
  rw [ellLocal,LinearEquiv.symm_apply_apply,ell_val]

theorem native_ell (hp : 1 ≤ p) (e : Fin (N k+1) ≃ Fin 6 ⊕ Fin (q+1)) (d : Exp q) :
    ell p (coefficient (sixSplit e (Equiv.refl _)) d (physicalNative k p)) = 0 := by
  let f := ZtoFlux k p ⟨physicalNative k p,native_mem k p hp⟩
  let g := fun _ : ℕ => (1 : ℝ)
  have hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j := fun _ _ _ => one_pos
  have hs := U_statistics hp (physicalNative_U k p)
  have hz := (original_Eq31 k p hp g 1 hg one_pos f hs).mpr ⟨1,(one_smul _ _).symm⟩
  obtain ⟨h₀,h₆⟩ := (originalH_zero_iff p g 1 hg one_pos _).mp hz
  have hi := (all_Q_iff_initial k p hp g hg f hs h₀).mp h₆
  have ht := JainA01EllBinding.all_ell_frames _ e f hs hi
  by_cases hd : coefficient (sixSplit e (Equiv.refl _)) d f.val = 0
  · change ell p (coefficient _ _ f.val) = 0
    rw [hd,map_zero]
  let v : Fin (q+1) → Fin (flux k p+1) := fun i =>
    ⟨d i,Nat.lt_succ_of_le (ext_degree _ d f hd i)⟩
  have h := ht v
  rw [spectatorExtractH_apply,ell_physical,extracted e (Equiv.refl _)] at h
  have he : configExponent (v ∘ (Equiv.refl _).symm) = d := Finsupp.ext fun _ => rfl
  rw [he] at h
  exact h

theorem U_ell (hp : 1 ≤ p) {f : P 5} (hf : f ∈ U 5 p) : ell p f = 0 := by
  let k := (p+1)*6+(sixCut p + 6 - p*Nat.choose 6 2 + 1)+2
  let q := 2*k-1
  have hk : 2 ≤ k := by unfold k; omega
  let e : Fin (N k+1) ≃ Fin 6 ⊕ Fin (q+1) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_sum,N,q]; omega)
  have h := component_U (sixCut p) hp hf
  rw [← physicalNative_slice (sixSplit e (Equiv.refl _)) hp (sixCut p) (by
    change k ≤ k+3; omega)] at h
  rw [← ell_grade hp f]
  suffices Submodule.span ℂ (Set.range (slice (sixCut p)
      (separate (sixSplit e (Equiv.refl _)) (physicalNative k p)))) ≤ LinearMap.ker (ell p)
      from this h
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d,rfl⟩
  change ell p (slice (sixCut p) (separate (sixSplit e (Equiv.refl _))
    (physicalNative k p)) d) = 0
  rw [slice,ell_grade hp]
  exact native_ell hp e d

end FQHEResearch.Exciton
