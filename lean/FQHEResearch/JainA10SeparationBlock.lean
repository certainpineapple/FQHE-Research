import FQHEResearch.JainA10SeparationOperator
import FQHEResearch.JainA10SeparationSymbol
import FQHEResearch.JainA10SeparationMultiplier
import FQHEResearch.JainA10SeparationHighest

/-! Paper I, (A.7) to (A.9). Isolate exactly one relative
angular momentum by subtracting a lift inside the physical subspace. -/

open MvPolynomial
namespace FQHEResearch.JainA10Separation
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree

variable {q F e T m d : ℕ} {A : Operator q F} {W : Submodule ℂ (P q)}

/-- The only input supplied by the spectator calculation (A.7).
The flux bound for this product will be proved, not required. -/
def DiagonalTests (A : Operator q F) (W : Submodule ℂ (P q)) (T e : ℕ) : Prop :=
  ∀ m ≤ T, ∀ v : FluxSpace q F, v.val ∈ W → Channel m v →
    ∀ w, Function.Injective w → (∀ i, w i ≠ 0) →
      ∀ f : FluxSpace q F, f.val = v.val * multiplier w e → eval w (A f).val = 0

def VanishesFrom (A : Operator q F) (W : Submodule ℂ (P q)) (m : ℕ) : Prop :=
  ∀ f : FluxSpace q F, f.val ∈ W → f.val ∈ relativeIdeal 0 Finset.univ m → A f = 0

def ClosedUnderMultiplier (W : Submodule ℂ (P q)) (e : ℕ) : Prop :=
  ∀ f ∈ W, ∀ w, f * multiplier w e ∈ W

/-- On the tested inputs the whole operator acts through its m block.
The higher components are discarded only inside W. -/
theorem isolate (hA : Rotational A) (hW : Invariant F W) (hc : ClosedUnderMultiplier W e)
    (hd : d+2*m = (q+1)*F) (hr : (q+1)*((q+1)*e) ≤ d)
    (hhigh : VanishesFrom A W (m+1)) {v : FluxSpace q F} (hv : Channel m v)
    (hw : v.val ∈ W) (w : Fin (q+1) → ℂ) (f : FluxSpace q F)
    (hf : f.val = v.val * multiplier w e) :
    A f = lift d (A v) (nodes w ((q+1)*e)) := by
  let g := nodes w ((q+1)*e)
  have hg : g.natDegree ≤ d := (degree_nodes _ _).trans hr
  have he : (f - lift d v g).val ∈ relativeIdeal 0 Finset.univ (m+1) := by
    rw [Submodule.coe_sub, hf]
    exact subtract_lift hv hd _ hg (multiplier_diagonal w e _)
  have hw' : f.val ∈ W := hf.symm ▸ hc _ hw w
  have h := hhigh (f - lift d v g) (W.sub_mem hw' (hW.lift_mem hw d g)) he
  rw [map_sub, sub_eq_zero, hA.map_lift d v hg] at h
  exact h

/-- A single descending step. The test at each generic w involves only
one input polynomial, with no freedom to move its roots independently. -/
theorem single_channel (hA : Rotational A) (hW : Invariant F W)
    (hc : ClosedUnderMultiplier W e) (ht : DiagonalTests A W T e)
    (hq : 1 ≤ q) (ha : T+q*((q+1)*e) ≤ F) (hb : (q+1)*((q+1)*e)+2*T ≤ (q+1)*F)
    (hm : m ≤ T) (hhigh : VanishesFrom A W (m+1))
    (v : FluxSpace q F) (hw : v.val ∈ W) (hv : Channel m v) : A v = 0 := by
  let d := (q+1)*F-2*m
  have hd : d+2*m = (q+1)*F := by unfold d; omega
  have hr : (q+1)*((q+1)*e) ≤ d := by unfold d; omega
  apply highest_zero (hA.channel hv) hq hd (by omega) hr
  intro w hi hn
  have hf : m+(q+1)*e ≤ F := by
    have he := Nat.mul_le_mul_right ((q+1)*e) hq
    rw [one_mul] at he
    omega
  let f : FluxSpace q F := ⟨_, input_flux hv hf w⟩
  rw [← isolate hA hW hc hd hr hhigh hv hw w f rfl]
  exact ht m hm v hw hv w hi hn f rfl

end FQHEResearch.JainA10Separation
