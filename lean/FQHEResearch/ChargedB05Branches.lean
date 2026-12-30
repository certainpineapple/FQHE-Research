import FQHEResearch.ChargedB05Formula
import FQHEResearch.ChargedB05Holes
import FQHEResearch.ChargedB05Family

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows JainA02PhysicalHilbert

variable {p m q u v J n : ℕ}

/-- A polynomial specifying the quotient highest weight, with a
physical lift orthogonal to the entire B01 sector. -/
def HasPeak (p m J : ℕ) (f : P q) : Prop :=
  ∃ x : H q (p*q+m), Peak p m J x ∧ f - polynomial q (p*q+m) x ∈ ordinary p m q

theorem HasPeak.scale {f : P q} (h : HasPeak p m J f) {c : ℂ} (hc : c ≠ 0) :
    HasPeak p m J (c • f) := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨c • x,⟨smul_ne_zero hc hx.ne,Submodule.smul_mem _ _ hx.extra,
    Submodule.smul_mem _ _ hx.mem,?_,?_⟩,?_⟩
  · rw [map_smul,hx.raise,smul_zero]
  · rw [map_smul,hx.weight,smul_comm c]
  · rw [map_smul,←smul_sub]
    exact Submodule.smul_mem _ _ he

theorem chain_peak (hp : 1 ≤ p) (hm : m+5 ≤ q+1) (hm' : 1 ≤ m)
    (hu : u ≤ m) (hv : v ≤ m+2) (σ : Fin q ≃ Fin u ⊕ Fin v)
    (hw : (q+1)*(m+2) = 2*(m+3)+u*(u+1)+v*(v-1)+J) :
    HasPeak p m J (coherent p m (input m (auxRatio (p*q) m) σ)) :=
  theta_peak hp (by omega) hm' _ (fun i=>chain_mem _ hu hv (σ i))
    (chain_nonzero hp hm hu hv σ) (chain_raise hp (by omega) hu hv σ)
    (chain_weight p m σ hw)

theorem first_peak (hn : 4 ≤ n) (hp : 1 ≤ p) :
    HasPeak p (n-1) (2*(n-2)) (firstExciton p (n-1) (2*n-1)) := by
  have h : 2*n-1 = (n-1)+(n-1+1) := by omega
  rw [first_formula p h]
  apply HasPeak.scale _ (pow_ne_zero _ (by norm_num))
  apply chain_peak hp (by omega) (by omega) le_rfl (by omega)
  zify [show 1 ≤ 2*n by omega,show 1 ≤ n by omega,show 2 ≤ n by omega,
    show 1 ≤ n-1+1 by omega]
  ring

theorem second_peak (hn : 4 ≤ n) (hp : 1 ≤ p) :
    HasPeak p (n-1) (2*(n-3)) (secondExciton p (n-1) (2*n-1)) := by
  have h : 2*n-1 = (n-1-1)+(n-1+2) := by omega
  rw [second_formula p (by omega) h]
  apply HasPeak.scale _ (pow_ne_zero _ (by norm_num))
  apply chain_peak hp (by omega) (by omega) (by omega) le_rfl
  zify [show 1 ≤ 2*n by omega,show 1 ≤ n by omega,show 3 ≤ n by omega,
    show 1 ≤ n-1 by omega,show 1 ≤ n-1+2 by omega]
  ring

end FQHEResearch.Exciton
