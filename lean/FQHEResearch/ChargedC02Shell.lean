import FQHEResearch.JainA10WindowReady
import FQHEResearch.JainA05TopBlock

/-! Paper II, C02. Arbitrary fixed body order. The finite-sphere
separation argument of Paper I works directly on the row space.
No identification of that space with a clustering kernel is needed. -/

namespace FQHEResearch.ChargedC02
open Filter JainA02OriginalEq13 JainA02FluxBasis JainA02PhysicalHilbert
open JainA01OriginalHamiltonian JainA05Uniform JainA05Eigenspace JainA05BodySum
open JainA05RankStability.Exterior JainA05LocalRows JainA05LocalRelabel
open JainA05Detector JainA05TopBlock JainA10Window

variable {p k T q r n F : ℕ} {b E : ℂ}

def ReadyThrough (k p T r : ℕ) : Prop :=
  ∀ q, 1 ≤ q → q+1 ≤ r → Ready k p T q

theorem ready_order (hp : 1 ≤ p) (T : ℕ) (_hq : 1 ≤ q) :
    ∀ᶠ k in atTop, Ready k p T q := by
  filter_upwards [eventually_ge_atTop (T + overhead q p), eventually_ge_atTop (3*(q+1)),
    eventually_ge_atTop (JainA10Probe.window q p T),
    eventually_ge_atTop (T+q*radial q p),
    eventually_ge_atTop ((q+1)*radial q p + 2*T)] with k h₁ h₂ h₃ h₄ h₅
  have hf := flux_lower hp k
  have hm : flux k p ≤ (q+1)*flux k p := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_,(slice_iff _ _ _ _).mpr (by omega),by omega,by omega,by omega⟩
  rw [particles]
  omega

theorem ready_through (hp : 1 ≤ p) (T r : ℕ) :
    ∀ᶠ k in atTop, ReadyThrough k p T r := by
  induction r with
  | zero => exact Eventually.of_forall fun _ _ _ h => by omega
  | succ r ih =>
    by_cases hr : 1 ≤ r
    · filter_upwards [ih,ready_order hp T hr] with k hk h
      intro q hq hqr
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hqr) with rfl | hl
      · exact h
      · exact hk q hq hl
    · exact Eventually.of_forall fun _ _ h h' => by omega

/-- A statement on the local action, independent of particle number. -/
def Silent (p r : ℕ) (A : Blocks F) : Prop :=
  ∀ q, 1 ≤ q → q+1 ≤ r → ∀ v : FluxSpace q F, v.val ∈ U q p → A q v = 0

theorem subset_zero {B : Terms n F} {A : Blocks F} (hp : 1 ≤ p)
    (ha : Uniform p r T B A) (hq : 1 ≤ q) (hr : q+1 ≤ r)
    (hz : ∀ v : FluxSpace q F, v.val ∈ U q p → A q v = 0)
    (f : FluxSpace n F) (hf : f.val ∈ U n p)
    (S : Finset (Fin (n+1))) (hs : S.card = q+1) (hn : S.card < n+1) :
    B S (physicalEquiv n F f) = 0 := by
  obtain ⟨u,e,rfl⟩ := inside_exists S hs hn
  apply wave_injective
  apply coefficient_ext e
  intro d
  rw [ha.local_action e hq hr f (JainA05Alternant.U_statistics hp hf),
    hz _ (coefficient_U e d hp hf),map_zero,map_zero]
  rfl

theorem closed_blocks (hp : 1 ≤ p) (hr : ReadyThrough k p T r)
    {B : Terms (N k) (flux k p)} {A : Blocks (flux k p)}
    (ha : Uniform p r T B A)
    (he : interaction r b B (target k p hp) = E • target k p hp) :
    Silent p r A := by
  induction r with
  | zero => intro q _ h; omega
  | succ q ih =>
    by_cases hq : 1 ≤ q
    · have hready := hr q hq le_rfl
      have hz := top_block hp hq hready ha he
      have hs (S : Finset (Fin (N k+1))) (hc : S.card = q+1) : B S (target k p hp) = 0 :=
        subset_zero hp ha hq le_rfl hz (ZtoFlux _ _ ⟨_,native_mem k p hp⟩)
          (physicalNative_U k p) S hc (by have := hready.size; omega)
      have hl := (interaction_step b E B (target k p hp) hs).mp he
      intro j hj h
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with rfl | ht
      · exact hz
      · exact ih (fun i hi h' => hr i hi (by omega)) (ha.mono (Nat.le_succ _)) hl j hj ht
    · intro j hj h
      omega

end FQHEResearch.ChargedC02
