import FQHEResearch.ChargedB03Readout

/-! The unconditional 3n bound on the image, and identification of
the possible loss of rank with failure of maximal pairing. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02RelativeIdeal JainA02PhysicalDelta JainA02GroupingShiftBridge
open JainA02MaximalPairs JainA02CompactPairing JainA02FiveShiftFactors
open JainA05PairMap JainA05LocalKernel

variable {n p : ℕ} {f Q : P (2*n)}

theorem full_pairing (hn : rename (pairs n) Q ≠ 0) :
    ∃ ρ, validPairing ρ ∧ rename ρ Q ≠ 0 ∧ pairCount ρ = n := by
  let e : Fin n ⊕ Fin 1 → Fin (2*n+1) :=
    (split n).symm ∘ Sum.map (fun i => (i,(0 : Fin 2))) id
  have hi : Function.Injective e := by
    intro x y he
    cases x <;> cases y <;> simp [e] at he ⊢ <;> exact he
  let ρ := e ∘ pairs n
  have he (j) : pairSize ρ (e j) =
      if j.isLeft then 2 else 1 := by
    unfold pairSize pairFiber
    simp only [ρ,Function.comp_apply,hi.eq_iff]
    cases j with
    | inl i => exact (paired n).center i
    | inr t => exact (paired n).single t
  have surj (j) (hj : 0 < pairSize ρ j) : ∃ l, e l = j := by
    obtain ⟨r,hr⟩ := Finset.card_pos.mp hj
    exact ⟨pairs n r,(Finset.mem_filter.mp hr).2⟩
  refine ⟨ρ,?_,?_,?_⟩
  · intro j
    by_cases h : 0 < pairSize ρ j
    · obtain ⟨l,rfl⟩ := surj j h
      rw [he]; split <;> omega
    omega
  · unfold ρ
    rw [← rename_rename]
    exact fun h => hn ((rename_injective e hi) (h.trans (map_zero _).symm))
  · have eq : Finset.univ.filter (fun j => pairSize ρ j = 2) =
        Finset.univ.image (fun i : Fin n => e (Sum.inl i)) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · intro hj
        obtain ⟨l,rfl⟩ := surj j (by omega)
        rw [he] at hj
        cases l with
        | inl i => exact ⟨i,rfl⟩
        | inr t => simp at hj
      · rintro ⟨i,rfl⟩
        rw [he]; rfl
    unfold pairCount
    rw [eq,Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (hi h))]
    simp

theorem full_readout (i : Fin n) (hf : f = Delta (2*n)^(p-1)*Q)
    (hQ : Residual Q) (hd : ∀ j, degreeOf j Q ≤ 3*n-1) :
    readout p i f ∈ topSpace i ∧ (readout p i f = 0 ↔ rename (pairs n) Q = 0) := by
  by_cases hz : rename (pairs n) Q = 0
  · have he : readout p i f = 0 := by
      simp only [readout,LinearMap.comp_apply,AlgHom.toLinearMap_apply,hf,
        cancel_mul _ (pow_ne_zero _ (Delta_ne _)),hz,map_zero]
    simp [he,hz]
  obtain ⟨ρ,hρ,hn,hk⟩ := full_pairing hz
  have ht := pairing_count_total ρ hρ
  rw [Fintype.card_fin] at ht
  have hs : singleCount ρ = 1 := by omega
  have hm (τ) (hv : validPairing τ) (_ : rename τ Q ≠ 0) : pairCount τ ≤ pairCount ρ := by
    have h := pairing_count_total τ hv
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨T,hT,he,L⟩ := maximal_layer (h:=0) (by have := i.isLt; omega) hQ hd hρ hn hm hk hs rfl
  obtain ⟨D,hD,hplace⟩ := L.top hT i
  have heq := (pairs_eq hQ (compact_paired ρ hρ hk hs)).trans he
  rw [readout_eq i hf heq hz hplace]
  exact ⟨D.prop,iff_of_false hD hz⟩

theorem image_dimension (i : Fin n) (hp : 1 ≤ p) (V : Submodule ℂ (P (2*n)))
    (hV : V ≤ K (2*n) p) (hd : ∀ f ∈ V, ∀ j, degreeOf j f ≤ flux n p) :
    Module.finrank ℂ (V.map (readout p i)) ≤ 3*n := by
  have hl : V.map (readout p i) ≤ topSpace i := by
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨Q,he,hQ,hb⟩ := divide hp (hV hf) (hd f hf)
    exact (full_readout i he hQ hb).1
  exact (Submodule.finrank_mono hl).trans (top_dimension i)

end FQHEResearch.SingleHole
