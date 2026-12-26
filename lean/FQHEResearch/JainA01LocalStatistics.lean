import FQHEResearch.JainA01PhysicalPermutations

open MvPolynomial Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalSU2
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxEigen
open FQHEResearch

theorem partial_perm_covariant {N : ℕ} (σ : Equiv.Perm (Fin (N+1))) (i : Fin (N+1)) (f : P N) :
    chargedPartial (σ i) (MvPolynomial.rename σ f)=MvPolynomial.rename σ (chargedPartial i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c=>simp [chargedPartial_C]
  | add f g hf hg=>simp [chargedPartial_add,hf,hg]
  | mul_X f j hf=>
    simp only [map_mul,rename_X,chargedPartial_mul,chargedPartial_X,hf,map_add]
    by_cases h:j=i
    · subst j; simp
    · have hne : σ j≠σ i:=σ.injective.ne h
      simp [h,hne]

theorem fullVector_perm {N : ℕ} (σ : Equiv.Perm (Fin (N+1))) (a : ℕ) (f : P N) :
    vectorField Finset.univ a (MvPolynomial.rename σ f)=
      MvPolynomial.rename σ (vectorField Finset.univ a f) := by
  unfold vectorField
  rw [map_sum]
  calc
    _ = ∑ i:Fin (N+1),(X (σ i):P N)^a*chargedPartial (σ i) (MvPolynomial.rename σ f) :=
      (Equiv.sum_comp σ (fun i=>(X i:P N)^a*chargedPartial i (MvPolynomial.rename σ f))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [partial_perm_covariant,map_mul,map_pow,rename_X]

theorem rename_full_X_sum {N : ℕ} (σ : Equiv.Perm (Fin (N+1))) :
    MvPolynomial.rename σ (∑ i:Fin (N+1),(X i:P N))=∑ i:Fin (N+1),X i := by
  rw [map_sum]
  simp only [rename_X]
  exact Equiv.sum_comp σ (fun i=>(X i:P N))

theorem permFlux_raise {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (f : FluxSpace N M) :
    permFlux σ (raiseFlux Finset.univ f)=raiseFlux Finset.univ (permFlux σ f) := by
  apply Subtype.ext
  rw [permFlux_val]
  change MvPolynomial.rename σ (vectorField Finset.univ 0 f.val)=
    vectorField Finset.univ 0 (permFlux σ f).val
  rw [← fullVector_perm,permFlux_val]

theorem permFlux_z {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (f : FluxSpace N M) :
    permFlux σ (zFlux Finset.univ f)=zFlux Finset.univ (permFlux σ f) := by
  apply Subtype.ext
  rw [permFlux_val]
  change MvPolynomial.rename σ (clusterTwiceZ M Finset.univ f.val)=
    clusterTwiceZ M Finset.univ (permFlux σ f).val
  rw [permFlux_val]
  unfold clusterTwiceZ
  simp only [map_sub,map_mul,rename_C,← fullVector_perm]

theorem permFlux_lower {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (f : FluxSpace N M) :
    permFlux σ (lowerFlux Finset.univ f)=lowerFlux Finset.univ (permFlux σ f) := by
  apply Subtype.ext
  rw [permFlux_val]
  change MvPolynomial.rename σ (clusterLower M Finset.univ f.val)=
    clusterLower M Finset.univ (permFlux σ f).val
  rw [permFlux_val]
  unfold clusterLower
  simp only [map_sub,map_mul,rename_C,rename_full_X_sum,← fullVector_perm]

noncomputable def permH {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) : H N M→ₗ[ℂ]H N M :=
  transport (permFlux σ)

theorem permH_inner {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (x y : H N M) :
    @inner ℂ _ _ (permH σ x) (permH σ y)=@inner ℂ _ _ x y := by
  obtain ⟨f,rfl⟩:=(physicalEquiv N M).surjective x
  obtain ⟨g,rfl⟩:=(physicalEquiv N M).surjective y
  unfold permH
  rw [transport_apply,transport_apply,physical_inner,physical_inner,permFlux_inner]

theorem permH_inverse {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (x : H N M) :
    permH σ.symm (permH σ x)=x := by
  obtain ⟨f,rfl⟩:=(physicalEquiv N M).surjective x
  unfold permH
  rw [transport_apply,transport_apply,permFlux_inverse]

theorem permH_raise {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (x : H N M) :
    permH σ (transport (raiseFlux Finset.univ) x)=transport (raiseFlux Finset.univ) (permH σ x) := by
  obtain ⟨f,rfl⟩:=(physicalEquiv N M).surjective x
  unfold permH
  simp only [transport_apply,permFlux_raise]

theorem permH_z {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (x : H N M) :
    permH σ (transport (zFlux Finset.univ) x)=transport (zFlux Finset.univ) (permH σ x) := by
  obtain ⟨f,rfl⟩:=(physicalEquiv N M).surjective x
  unfold permH
  simp only [transport_apply,permFlux_z]

theorem permH_lower {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (x : H N M) :
    permH σ (transport (lowerFlux Finset.univ) x)=transport (lowerFlux Finset.univ) (permH σ x) := by
  obtain ⟨f,rfl⟩:=(physicalEquiv N M).surjective x
  unfold permH
  simp only [transport_apply,permFlux_lower]

theorem permH_peak_stable {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (c : ℕ)
    (x : H N M) (hx : x∈peakSpace Finset.univ c) :
    permH σ x∈peakSpace Finset.univ c := by
  obtain ⟨hR,hZ⟩:=(peak_mem Finset.univ c x).mp hx
  apply (peak_mem Finset.univ c _).mpr
  rw [← permH_raise,← permH_z,hR,map_zero,hZ,map_smul]
  exact ⟨rfl,rfl⟩

theorem permH_peak_orth_stable {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (c : ℕ)
    (x : H N M) (hx : x∈(peakSpace Finset.univ c)ᗮ) :
    permH σ x∈(peakSpace Finset.univ c)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  have hmem := permH_peak_stable σ.symm c y hy
  have hzero := (Submodule.mem_orthogonal _ _).mp hx (permH σ.symm y) hmem
  have h:=permH_inner σ (permH σ.symm y) x
  rw [show permH σ (permH σ.symm y)=y by simpa only [Equiv.symm_symm] using permH_inverse σ.symm y] at h
  exact h.trans hzero

/-- Full local physical permutation preserves the true highest
sector, and its orthogonal projector commutes with relabeling. -/
theorem permH_peakProjection {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (c : ℕ) (x : H N M) :
    peakProjection Finset.univ c (permH σ x)=permH σ (peakProjection Finset.univ c x) := by
  let K:=peakSpace (N:=N) (M:=M) Finset.univ c
  let y:=peakProjection Finset.univ c x
  have hy : y∈K:=(K.orthogonalProjection x).prop
  have hz : x-y∈Kᗮ:=K.sub_orthogonalProjection_mem_orthogonal x
  have hproj : peakProjection Finset.univ c (permH σ (x-y))=0 :=
    (peakProjection_zero Finset.univ c _).mpr (permH_peak_orth_stable σ c _ hz)
  have hyproj : peakProjection Finset.univ c (permH σ y)=permH σ y :=
    peakProjection_self _ _ _ (permH_peak_stable σ c _ hy)
  change peakProjection Finset.univ c (permH σ x)=permH σ y
  calc
    _=peakProjection Finset.univ c (permH σ (y+(x-y))) := by congr 2; abel
    _=_ := by rw [map_add,map_add,hyproj,hproj,add_zero]

end FQHEResearch.JainA01LocalStatistics
