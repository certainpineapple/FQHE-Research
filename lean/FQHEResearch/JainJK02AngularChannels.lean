import FQHEResearch.JainA02PhysicalH0

open scoped BigOperators
namespace FQHEResearch.JainJK02AngularChannels
open JainA02PhysicalH0 JainA02AngularProjector JainA02PhysicalRelative
open JainA02FluxBasis JainA02FluxOperators JainA02PhysicalHilbert
open JainA02LadderAlgebra JainA02FluxEigen

/-- All physical copies of precisely one relative-angular deficit.
If the weight is impossible the span is zero, hence its projector
vanishes automatically. No multiplicity choice. -/
noncomputable def angularChannel {N M : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) :
    Submodule ℂ (H N M) :=
  Submodule.span ℂ {w | ∃ f : FluxSpace N M, ∃ r : ℕ,
    raiseFlux S f=0 ∧ zFlux S f=weightAt M S a•f ∧
    w=physicalEquiv N M (descent (lowerFlux S) r f)}

noncomputable def angularChannelProj {N M : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) :
    H N M→ₗ[ℂ]H N M :=
  (angularChannel S a).subtype.comp (angularChannel (M:=M) S a).orthogonalProjection.toLinearMap

theorem angularChannelProj_zero {N M : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) (x : H N M) :
    angularChannelProj S a x=0 ↔ x∈(angularChannel S a)ᗮ := by
  change ((angularChannel S a).orthogonalProjection x:H N M)=
    ((0:angularChannel (M:=M) S a):H N M) ↔ _
  rw [← Subtype.ext_iff,Submodule.orthogonalProjection_eq_zero_iff]

theorem lowProjector_channel_iff {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) (x : H N M) :
    lowProjector S c x=0 ↔ ∀ a<c, angularChannelProj S a x=0 := by
  have hzero : lowProjector S c x=0 ↔ x∈(lowRelativeSpan S c)ᗮ := by
    change ((lowRelativeSpan S c).orthogonalProjection x:H N M)=
      ((0:lowRelativeSpan (M:=M) S c):H N M) ↔ _
    rw [← Subtype.ext_iff,Submodule.orthogonalProjection_eq_zero_iff]
  rw [hzero]
  constructor
  · intro h a ha
    apply (angularChannelProj_zero S a x).mpr
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    apply (Submodule.mem_orthogonal _ _).mp h y
    have hle : angularChannel (M:=M) S a≤lowRelativeSpan S c := by
      apply Submodule.span_le.mpr
      rintro z ⟨f,r,hR,hZ,rfl⟩
      exact Submodule.subset_span ⟨f,a,r,ha,hR,hZ,rfl⟩
    exact hle hy
  · intro h
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy=>
      obtain ⟨f,a,r,ha,hR,hZ,rfl⟩:=hy
      exact (Submodule.mem_orthogonal _ _).mp
        ((angularChannelProj_zero S a x).mp (h a ha)) _
        (Submodule.subset_span ⟨f,r,hR,hZ,rfl⟩)
    | zero=>exact inner_zero_left _
    | add y z hy hz ihy ihz=>rw [inner_add_left,ihy,ihz,add_zero]
    | smul b y hy ih=>rw [inner_smul_left,ih,mul_zero]

theorem angularChannelProj_expectation {N M : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) (x : H N M) :
    (@inner ℂ _ _ x (angularChannelProj S a x)).re=‖angularChannelProj S a x‖^2 := by
  let K:=angularChannel (M:=M) S a
  let y:=angularChannelProj S a x
  have hy : y∈K:=(K.orthogonalProjection x).prop
  have hz : x-y∈Kᗮ:=K.sub_orthogonalProjection_mem_orthogonal x
  have h:=(Submodule.mem_orthogonal K (x-y)).mp hz y hy
  have h' : @inner ℂ _ _ (x-y) y=0 := by
    have he:=congrArg (starRingEnd ℂ) h
    simpa only [inner_conj_symm,map_zero] using he
  change (@inner ℂ _ _ x y).re=‖y‖^2
  have he : x=(x-y)+y:=by abel
  conv_lhs => rw [he]
  rw [inner_add_left,h',zero_add,inner_self_eq_norm_sq_to_K]
  first
  | exact Complex.ofReal_re (‖y‖ ^ 2)
  | rfl
  | norm_num [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]

end FQHEResearch.JainJK02AngularChannels
