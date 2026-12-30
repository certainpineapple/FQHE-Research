import FQHEResearch.ChargedC02Lift

/-! Calibrate the same electronic detector on all orders of the pole
construction, with one extra clearing point beyond the B01 range. -/

namespace FQHEResearch.ChargedC02
open ChargedC01 JainA02RelativeIdeal JainA05LocalRows JainA02FluxBasis
noncomputable section

variable {p k q r : ℕ} {x y : ℂ} {S : Finset ℂ}

def poleFamily (p k q : ℕ) (S : Finset ℂ) : Set (P q) :=
  {f | ∃ (r : ℕ) (t : Args r) (m : Marks q r) (d : Fin (q+1) → Row),
    r ≤ k ∧ Function.Injective t ∧ (∀ i, t i ∈ S) ∧ Distinct m ∧
    (∀ i, m i = none → d i ∈ chargedOriginalRowSpace (k-r) ((p*q+r:ℕ):ℂ)) ∧
    Extracts (jet r) (state p S t m d) (denom q S * f)}

def Calibrated (p k : ℕ) (S : Finset ℂ) (Z : Fin (width k) → Probe) (x y : ℂ)
    (L : P (width k+1) →ₗ[ℂ] ℂ) : Prop :=
  ∀ {r : ℕ} (t : Args r) (m : Marks (width k+1) r) (d : Fin (width k+2) → Row)
    (f : P (width k+1)), r ≤ k → Function.Injective t → Distinct m →
    (∀ i, m i = none →
      d i ∈ chargedOriginalRowSpace (k-r) ((p*(width k+1)+r:ℕ):ℂ)) →
    Extracts (jet r) (state p S t m d) (denom _ S * f) →
      L f = ChargedC02.residue p S t m d x (valueB y) Z

theorem width_eq (k : ℕ) : width k = 2*k := by rw [width,chargedB02RemainingCount_eq,zero_add]

theorem fresh (S : Finset ℂ) (k : ℕ) :
    ∃ z : Fin k → ℂ, Function.Injective z ∧ ∀ i, z i ∉ S := by
  obtain ⟨T,hT,hc⟩ := S.finite_toSet.infinite_compl.exists_subset_card_eq k
  let e : Fin k ≃ T := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hc)).symm
  exact ⟨fun i => e i,Subtype.val_injective.comp e.injective,fun i => hT (e i).prop⟩

theorem calibrate (hp : 1 ≤ p) (hc : S.card+1 = k)
    (hx : x ∈ S) (hy : y ∈ S) {z : Fin k → ℂ} (hz : Function.Injective z)
    (hs : ∀ i, z i ∉ S) :
    let κ := chargedPowerKappa p (k+S.card+2) (k+S.card+3)
    ∃ L, Calibrated p k S (centres κ (chargedPowerC p) z) x y L := by
  intro κ
  have he : k+S.card+2 = 2*k+1 := by omega
  obtain ⟨D,hD⟩ := detector hp he hx hy z hz hs
  refine ⟨D.comp (LinearMap.mul ℂ _ (denom _ S)),?_⟩
  intro r t m d f hr ht hm hd hf
  refine hD t m d _ ht hm ?_ hf
  intro u i
  rw [show k+S.card+2 = width k+1 by rw [width_eq,he]]
  exact cleared_mem (Nat.mul_pos hp (Nat.succ_pos _)) hr S t u (m i) (hd i)

theorem Calibrated.old {T : Finset ℂ} {Z : Fin (width k) → Probe}
    {L : P (width k+1) →ₗ[ℂ] ℂ} (hL : Calibrated p k (insert x T) Z x y L)
    (hx : x ∉ T) (hy : y ∈ T) {f : P (width k+1)} (hf : f ∈ poleFamily p k _ T) :
    L f = 0 := by
  obtain ⟨r,t,m,d,hr,ht,hs,hm,hd,hf⟩ := hf
  rw [hL t m d f hr ht hm hd (extract_insert hx hs hf)]
  exact missing (x:=x) (y:=y) (t:=t) (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hy)
    (Or.inl fun i e => hx (e ▸ hs i)) d Z

end
end FQHEResearch.ChargedC02
