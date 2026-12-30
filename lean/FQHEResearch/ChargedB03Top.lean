import FQHEResearch.ChargedB03Weights

/-! The marked two-plus-one cluster in the top layer. The extra
five-particle zeros cancel the full denominator at the mark. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02CompactEq14 JainA02Eq15MixedFactor

variable {k h s : ℕ} {T : RPoly k s}

theorem Layer.five_place (L : Layer h T) (a : Fin s → Fin k) (t : Fin s)
    (j : Fin k) (hj : j ≠ a t) :
    rename (collapseAny j (a t)) (place a T) = 0 := by
  let f := collapseAny j (a t) ∘ Sum.elim id a
  have he : f ∘ collapseCenterPair j (a t) t = f := by
    funext x
    cases x with
    | inr u => rfl
    | inl i =>
      by_cases hi : i = j ∨ i = a t
      · rcases hi with rfl|rfl <;> simp [collapseCenterPair,f,collapseAny]
      · simp [collapseCenterPair,hi]
  rw [place,rename_rename]
  change rename f T = 0
  rw [← he,← rename_rename,L.five _ _ hj,map_zero]

theorem Layer.weight_dvd (L : Layer h T) (a : Fin s → Fin k) (t : Fin s) :
    weight (a t) ∣ place a T :=
  nodes_dvd (Finset.not_mem_erase _ _) fun j hj => L.five_place a t j (Finset.mem_erase.mp hj).1

noncomputable def topSpace (i : Fin k) : Submodule ℂ (Centers k) where
  carrier := {D | (∀ j, degreeOf j D ≤ if j = i then 2 else 1) ∧
    ∀ σ : Equiv.Perm (Fin k), σ i = i → rename σ D = D}
  zero_mem' := ⟨by simp,by simp⟩
  add_mem' := by
    rintro D E ⟨hd,hs⟩ ⟨he,ht⟩
    refine ⟨fun j => (degreeOf_add_le _ _ _).trans (max_le (hd j) (he j)),?_⟩
    intro σ hσ
    rw [map_add,hs σ hσ,ht σ hσ]
  smul_mem' := by
    rintro c D ⟨hd,hs⟩
    refine ⟨fun j => ?_,fun σ hσ => by rw [map_smul,hs σ hσ]⟩
    rw [smul_eq_C_mul]
    exact (degreeOf_mul_le _ _ _).trans (by simpa using hd j)

theorem Layer.top {T : RPoly k 1} (L : Layer 0 T) (hn : T ≠ 0) (i : Fin k) :
    ∃ D : topSpace i, D.val ≠ 0 ∧ place (fun _ => i) T = weight i * D.val := by
  obtain ⟨D,hd⟩ := L.weight_dvd (fun _ => i) 0
  have hD : D ≠ 0 := fun e => L.one_ne hn i (by rw [hd,e,mul_zero])
  refine ⟨⟨D,?_,?_⟩,hD,hd⟩
  · intro j
    have he : place (fun _ => i) T = denom (fun _ : Fin 1 => i) * D := by
      simpa [denom] using hd
    have hb := L.budget he hD j
    by_cases h : j = i
    · subst j; simpa [marks] using hb
    simpa [marks,Ne.symm h,h] using hb
  · intro σ hσ
    have he := L.place_perm (fun _ => i) σ
    simp only [Function.comp_def,hσ] at he
    rw [hd,map_mul,weight_perm,hσ] at he
    exact mul_left_cancel₀ (weight_ne _) he

end FQHEResearch.SingleHole
