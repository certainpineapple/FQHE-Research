import FQHEResearch.ChargedF03Rows
import FQHEResearch.JainA05CoefficientDegree
import FQHEResearch.JainA05RankStabilityClosure

/-! Paper IV, P.1. Particle support in monomial coordinates, with an
arbitrary split of the electron labels. Both degree bounds and the
uncapped differential-row conditions descend to the retained side. -/

namespace FQHEResearch.ParticleSupport
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA02FluxBasis
open JainA05LocalRows ManyHoles

variable {n u r s h p : ℕ}

noncomputable def support (e : Split n u r) (S : Submodule ℂ (P n)) :
    Submodule ℂ (P r) :=
  Submodule.span ℂ {g | ∃ f ∈ S, ∃ d, coefficient e d f = g}

theorem support_le {e : Split n u r} {S : Submodule ℂ (P n)} {T : Submodule ℂ (P r)} :
    support e S ≤ T ↔ ∀ f ∈ S, ∀ d, coefficient e d f ∈ T := by
  rw [support,Submodule.span_le]
  constructor
  · exact fun h f hf d => h ⟨f,hf,d,rfl⟩
  · rintro h _ ⟨f,hf,d,rfl⟩
    exact h _ hf d

theorem slice_mem (e : Split n u r) {S : Submodule ℂ (P n)}
    {f : P n} (hf : f ∈ S) (d : Exp u) : coefficient e d f ∈ support e S :=
  support_le.mp le_rfl f hf d

theorem support_mono (e : Split n u r) {S T : Submodule ℂ (P n)} (hst : S ≤ T) :
    support e S ≤ support e T :=
  support_le.mpr fun _ hf d => slice_mem e (hst hf) d

theorem support_ne_bot (e : Split n u r) {S : Submodule ℂ (P n)} (hs : S ≠ ⊥) :
    support e S ≠ ⊥ := by
  intro he
  apply hs
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  apply JainA05Detector.coefficient_ext e
  intro d
  rw [map_zero]
  have hm := slice_mem e hf d
  rwa [he,Submodule.mem_bot] at hm

theorem support_cap (e : Split n u r) {M : ℕ} :
    support e (FluxSpace n M) ≤ FluxSpace r M :=
  support_le.mpr fun f hf d => JainA05CoefficientDegree.coefficient_flux e d ⟨f,hf⟩

theorem support_W (e : Split (q s h) u r) (hp : 1 ≤ p) :
    support e (W s h p) ≤ U r p ⊓ FluxSpace r (flux s h p) :=
  le_inf (support_le.mpr fun _ hf d => coefficient_U e d hp hf.1)
    ((support_mono e inf_le_right).trans (support_cap e))

theorem support_chain (e : Split (q s h) u r) (hp : 1 ≤ p) :
    support e (Cmin s h p) ≤ support e (CF s h p) ∧
    support e (CF s h p) ≤ support e (W s h p) ∧
    support e (W s h p) ≤ U r p ⊓ FluxSpace r (flux s h p) :=
  ⟨support_mono e (Cmin_le_CF _ _ _),support_mono e (CF_le_W _ _ _),support_W e hp⟩

def cutoff (s p : ℕ) := s / (p+1)

/-- The traced-out side satisfies precisely the B.4 size condition. -/
theorem exterior_bound (e : Split (q s h) u r) :
    mu s h + p*(r+1) + 4 ≤ u+1 ↔ r+1 ≤ cutoff s p := by
  have hs := Fintype.card_congr e
  simp only [Fintype.card_fin,Fintype.card_sum,q] at hs
  rw [cutoff,Nat.le_div_iff_mul_le (by omega),Nat.mul_comm (r+1),Nat.add_mul,Nat.one_mul,mu]
  omega

theorem exterior_injective (e : Split (q s h) u r) (hp : 1 ≤ p)
    (hk : r+1 ≤ cutoff s p) :
    Function.Injective (chargedPowerActualProjection p (mu s h + p*(r+1)) u) :=
  chargedPowerActualProjection_injective _ _ _ hp ((exterior_bound e).mpr hk)

theorem retained_flux (e : Split (q s h) u r) :
    p*r + (mu s h + p*(u+1)) = flux s h p := by
  have hs := Fintype.card_congr e
  simp only [Fintype.card_fin,Fintype.card_sum] at hs
  rw [flux,show q s h = r + (u+1) by omega]
  ring

end FQHEResearch.ParticleSupport
