import FQHEResearch.JainA05Uniform
import FQHEResearch.JainA05LocalEquality
import FQHEResearch.JainA10Separation

/-! Paper I, §12 and Appendix A. The highest surviving body order
annihilates every member of the actual lower-body kernel, one subset
at a time. We use the finite-sphere proof also for fixed cutoffs. -/

namespace FQHEResearch.JainA05TopBlock
open JainA02RelativeIdeal JainA02PhysicalHilbert JainA02FluxBasis
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA05Eigenspace
open JainA05RankStability.Exterior JainA05Detector JainA05LocalAction
open JainA05BodySum JainA05Cutoff JainA05Uniform JainA05LocalRows
open JainA05ProbeWindow JainA05LocalRestriction JainA05LocalRelabel
open JainA05LocalKernel JainA05LocalEquality JainA10Separation JainA10Window

variable {k p q T : ℕ} {b E : ℂ} {B : Terms (N k) (flux k p)} {A : Blocks (flux k p)}

theorem Z_K (f : Z k p) : f.val ∈ JainA05LocalKernel.K (N k) p := by
  let g : ℕ → ℝ := fun _ => 1
  have hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j := fun _ _ _ => one_pos
  exact (K_physical p g hg (ZtoFlux k p f)).mpr
    ((physical_kernel_iff_Z k p g hg (ZtoFlux k p f)).mp f.prop)

theorem top_block (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : Ready k p T q)
    (ha : Uniform p (q+1) T B A)
    (he : interaction (q+1) b B (target k p hp) = E • target k p hp)
    (v : FluxSpace q (flux k p)) (hv : v.val ∈ U q p) : A q v = 0 := by
  obtain ⟨h,hh⟩ := prolong A
  refine local_zero_of_detector hp hq hr (ha.rotational q hq le_rfl)
    (ha.cutoff q hq le_rfl) (hh q) (extend_acts (split q) (h q)) ?_ v hv
  intro w _ _
  let F := ZtoFlux k p ⟨physicalNative k p,native_mem k p hp⟩
  have hy : JainA05ProbeTerms.OnState (q+1) h (physicalNative k p)
      (fun S => wave _ _ (B S (physicalEquiv _ _ F))) := by
    intro u j e hj hr'
    exact ha.on_state F (native_mem k p hp).parity hh e hj hr'
  have hm := congrArg (wave (N k) (flux k p)) he
  change wave _ _ (interaction (q+1) b B (physicalEquiv _ _ F)) =
    wave _ _ (E • physicalEquiv _ _ F) at hm
  rw [interaction_apply,map_add,map_sum,map_smul,map_smul,wave_physical] at hm
  exact detector_on_window hp hq hr hy hm w

theorem top_subset (hp : 1 ≤ p) (hq : 1 ≤ q) (h4 : q ≤ 4) (hr : Ready k p T q)
    (ha : Uniform p (q+1) T B A)
    (he : interaction (q+1) b B (target k p hp) = E • target k p hp)
    (f : Z k p) (S : ParticleSet (N k)) (hs : S.card = q+1) :
    B S (toSphere k p f) = 0 := by
  have hl := hr.size
  obtain ⟨u,e,rfl⟩ := inside_exists S hs (by omega)
  apply wave_injective
  apply coefficient_ext e
  intro d
  change coefficient e d (wave _ _ (B (insideSet e) (physicalEquiv _ _ (ZtoFlux k p f)))) = _
  rw [ha.local_action e hq le_rfl (ZtoFlux k p f) f.prop.parity,
    top_block hp hq hr ha he, map_zero,map_zero]
  · rfl
  · rw [U_eq_K q p hp hq h4]
    exact coefficient_K e d (Z_K f)

end FQHEResearch.JainA05TopBlock
