import FQHEResearch.ChargedC02Calibration

/-! The additional two-point states, and detectors for them that
annihilate every old marked state, also those with two marks. -/

namespace FQHEResearch.ChargedC02
open ChargedC01 JainA02RelativeIdeal JainA05LocalRows JainA02FluxBasis
noncomputable section

variable {p k : ℕ} {x : ℂ} {T : Finset ℂ}

def pairNodes (x y : ℂ) : Args 2 := Fin.cons x (fun _ => y)

theorem pair_inj (y : T) (hx : x ∉ T) : Function.Injective (pairNodes x y) := by
  have h : x ≠ y.val := fun he => hx (he.symm ▸ y.prop)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pairNodes,h,h.symm]

theorem pair_in (x : ℂ) (y : T) : ∀ i, pairNodes x y i ∈ insert x T := by
  intro i
  fin_cases i <;> simp [pairNodes,y.prop]

abbrev capped (p k q : ℕ) := (U q p ⊓ FluxSpace q (p*q+k) : Submodule ℂ (P q))

theorem extra_state (hp : 1 ≤ p) (hc : T.card+2 = k) (hs : 0 ∉ insert x T)
    (hx : x ∉ T) {z : Fin k → ℂ} (hz : Function.Injective z) (ho : ∀ i, z i ∉ insert x T)
    {κ : ℂ} (hκ : κ ≠ 0) (D : T → P (width k+1) →ₗ[ℂ] ℂ)
    (hD : ∀ y : T, Calibrated p k (insert x T) (centres κ (chargedPowerC p) z) x y (D y))
    (y : T) :
    ∃ f : capped p k (width k+1), D y f.val ≠ 0 ∧ ∀ w : T, w ≠ y → D w f.val = 0 := by
  let t := pairNodes x y
  let S := insert x T
  let Z := centres κ (chargedPowerC p) z
  have ht : Function.Injective t := pair_inj y hx
  have hm : ∀ i, t i ∈ S := pair_in x y
  obtain ⟨d,hd,hdet⟩ := centre_basis p (show k-2+2 = k by omega) hz ho hm hκ
  have hd' (i) : twoMarks (width k) i = none →
      extendRows d i ∈ chargedOriginalRowSpace (k-2) ((p*(width k+1)+2:ℕ):ℂ) := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
    · simp [twoMarks]
    · simp [twoMarks]
    · intro _
      change d a ∈ _
      simpa only [width_eq] using hd a
  obtain ⟨f,hf,he⟩ := realize_rows hp (Nat.succ_pos _) (show 2 ≤ k by omega)
    hs t two_distinct _ hd'
  have hr (w : T) := hD w t _ _ _ (by omega) ht two_distinct hd' he
  refine ⟨⟨f,hf⟩,?_,fun w hw => ?_⟩
  · rw [hr]
    exact matching ht hm d Z hdet
  · rw [hr]
    apply missing (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem w.prop)
    right
    have h1 : x ≠ w.val := fun e => hx (e.symm ▸ w.prop)
    have h2 : y.val ≠ w.val := fun e => hw (Subtype.ext e.symm)
    intro i
    fin_cases i <;> simp [t,pairNodes,h1,h2]

theorem extras (hp : 1 ≤ p) (hc : T.card+2 = k) (ht : 0 ∉ T) :
    ∃ (D : T → P (width k+1) →ₗ[ℂ] ℂ) (v : T → capped p k (width k+1)),
      (∀ y, D y (v y).val ≠ 0) ∧ (∀ y w, w ≠ y → D w (v y).val = 0) ∧
      ∀ w, ∀ f ∈ poleFamily p k (width k+1) T, D w f = 0 := by
  obtain ⟨x,hx⟩ := Infinite.exists_not_mem_finset (insert 0 T)
  rw [Finset.mem_insert,not_or] at hx
  let S := insert x T
  have hs : 0 ∉ S := by simp [S,Ne.symm hx.1,ht]
  have hS : S.card+1 = k := by rw [Finset.card_insert_of_not_mem hx.2,hc]
  obtain ⟨z,hz,ho⟩ := fresh S k
  choose D hD using fun y : T => calibrate hp hS (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem y.prop) hz ho
  choose v hv hw using extra_state hp hc hs hx.2 hz ho (kappa_ne (a:=k+S.card+2) p (by omega)) D hD
  exact ⟨D,v,hv,hw,fun w _ hf => Calibrated.old (@hD w) hx.2 w.prop hf⟩

end
end FQHEResearch.ChargedC02
