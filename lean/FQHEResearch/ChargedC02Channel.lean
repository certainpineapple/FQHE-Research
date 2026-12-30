import FQHEResearch.ChargedC02Matrix
import FQHEResearch.ChargedC02Shell
import FQHEResearch.ChargedC01Restriction

/-! Paper II, C02. Coordinates in one flux-independent highest-weight
basis. The restriction to U is taken only after fixing the matrix
on the entire multiplicity space. -/

open Filter MvPolynomial
namespace FQHEResearch.ChargedC02
open JainA02RelativeIdeal JainA02FluxBasis JainA08Occupation
open JainA05LocalRows JainA05Uniform JainA05Alternant JainA10Separation

variable {p q m T r : ℕ}

/-- A fixed polynomial basis of the full physical highest-weight space.
F below is the actual flux and is the sole argument of the local block. -/
def AlgebraicChannel (p m : ℕ) (A : ∀ F, Operator q F) : Prop :=
  ∃ (d : ℕ) (J : (Fin d → ℂ) →ₗ[ℂ] P q), Function.Injective J ∧
    (∀ f : P q, f ∈ LinearMap.range J ↔
      Statistics p f ∧ IsHomogeneous f m ∧ clusterRaise Finset.univ f = 0) ∧
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra (Polynomial ℂ) R) (_ : IsDomain R)
      (D : Branch R) (M : Matrix (Fin d) (Fin d) R),
      ∀ᶠ F in atTop, ∀ x, ∀ v : FluxSpace q F, v.val = J x →
        (A F v).val = J ((D.matrix M F).mulVecLin x)

theorem eventually_capped (f : P q) :
    ∀ᶠ F in atTop, f ∈ FluxSpace q F := by
  change ∀ᶠ F in atTop, ∀ i, degreeOf i f ≤ F
  exact eventually_all.mpr fun i => eventually_ge_atTop _

theorem channel_transfer (hp : 1 ≤ p) {A : ∀ F, Operator q F}
    (ha : AlgebraicChannel p m A) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hz : ∀ᶠ k in atTop, ∀ v : FluxSpace q (φ k), v.val ∈ U q p → A (φ k) v = 0) :
    ∀ᶠ F in atTop, ∀ v : FluxSpace q F, v.val ∈ U q p → Channel m v → A F v = 0 := by
  obtain ⟨d,J,hJ,hbasis,R,_,_,_,D,M,hM⟩ := ha
  let S := (U q p).comap J
  have h : ∀ x ∈ S, ∀ᶠ k in atTop, (D.matrix M (φ k)).mulVecLin x = 0 := by
    intro x hx
    filter_upwards [hz,hφ.eventually hM,hφ.eventually (eventually_capped (J x))]
      with k hk he hf
    let v : FluxSpace q (φ k) := ⟨J x,hf⟩
    apply hJ
    rw [← he x v rfl,hk v hx,map_zero]
    rfl
  filter_upwards [D.kernel_transfer M hφ S h,hM] with F hF he
  intro v hv hm
  obtain ⟨x,hx⟩ := (hbasis v.val).mpr
    ⟨U_statistics hp hv,hm.homogeneous,congrArg Subtype.val hm.1⟩
  have h0 := LinearMap.mem_ker.mp (hF (show x ∈ S from
    (show J x ∈ U q p by rwa [hx])))
  apply Subtype.ext
  rw [he x v hx.symm,h0,map_zero]
  rfl

def AlgebraicBlocks (p r T : ℕ) (A : ∀ F, Blocks F) : Prop :=
  ∀ q, 1 ≤ q → q+1 ≤ r → ∀ m ≤ T, AlgebraicChannel p m (fun F => A F q)

theorem blocks_transfer (hp : 1 ≤ p) {A : ∀ F, Blocks F}
    (ha : AlgebraicBlocks p r T A) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hz : ∀ᶠ k in atTop, Silent p r (A (φ k))) :
    ∀ᶠ F in atTop, ∀ q, 1 ≤ q → q+1 ≤ r → ∀ m ≤ T,
      ∀ v : FluxSpace q F, v.val ∈ U q p → Channel m v → A F q v = 0 := by
  have h : ∀ᶠ F in atTop, ∀ q ∈ Finset.Ico 1 r, ∀ m ∈ Finset.range (T+1),
      ∀ v : FluxSpace q F, v.val ∈ U q p → Channel m v → A F q v = 0 := by
    apply (eventually_all_finset _).mpr
    intro q hq
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hq
    apply (eventually_all_finset _).mpr
    intro m hm
    exact channel_transfer hp (ha q hl hu m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
      hφ (hz.mono fun _ h => h q hl hu)
  exact h.mono fun _ h q hl hu m hm =>
    h q (Finset.mem_Ico.mpr ⟨hl,hu⟩) m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

end FQHEResearch.ChargedC02
