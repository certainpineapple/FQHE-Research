import FQHEResearch.ChargedB03Placement

/-! A converse to placement, without any generic-position assumption
on the centers. The last step also applies to a lone singleton. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02CompactEq14

variable {k h s : ℕ} {T : RPoly k s}

theorem Layer.ext (L : Layer h T)
    (hz : ∀ a : Fin s → Fin k, (∀ i, marks a Finset.univ i ≤ 2) → place a T = 0) :
    T = 0 := by
  have hc := L.count
  let t₀ : Fin s := ⟨0,by omega⟩
  have hk := L.single t₀
  have aux (d : ℕ) (S : Finset (Fin s)) (hd : s ≤ S.card+d)
      (a : Fin s → Fin k) (hm : ∀ i, marks a S i ≤ 2) :
      rename (partialPlace a S) T = 0 := by
    induction d generalizing S a with
    | zero =>
      have hb : S.card ≤ s := by simpa using Finset.card_le_univ S
      have hs : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; omega)
      subst S
      have he : partialPlace a Finset.univ = Sum.inl ∘ Sum.elim id a := by
        funext x
        cases x <;> simp [partialPlace]
      rw [he,← rename_rename]
      exact (congrArg (rename Sum.inl) (hz a hm)).trans (map_zero _)
    | succ d ih =>
      by_cases hf : S = Finset.univ
      · exact ih S (by simp [hf]) a hm
      have hS : S ⊂ Finset.univ := ⟨Finset.subset_univ _,fun he => hf
        (Finset.eq_univ_of_forall (fun i => he (Finset.mem_univ i)))⟩
      obtain ⟨t,_,ht⟩ := Finset.exists_of_ssubset hS
      have hl : S.card < s := by
        simpa using Finset.card_lt_card hS
      let A := Finset.univ.filter fun i => marks a S i < 2
      let e : Fin k ↪ Fin k ⊕ Fin s := ⟨Sum.inl,Sum.inl_injective⟩
      apply nodes_ext (S:=A.map e) (b:=Sum.inr t)
      · simp [e]
      · rw [Finset.card_map]
        have ha : k ≤ A.card + h := available a S (by omega)
        have := L.single t
        have := partial_degree T a ht
        omega
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        change rename (collapseAny (Sum.inl i) (Sum.inr t)) _ = _
        rw [rename_rename,partial_extend a ht]
        exact ih _ (by rw [Finset.card_insert_of_not_mem ht]; omega) _
          (marks_extend ht hm (Finset.mem_filter.mp hi).2)
  let i₀ : Fin k := ⟨0,by omega⟩
  have he : partialPlace (fun _ : Fin s => i₀) ∅ = id := by
    funext x
    cases x <;> simp [partialPlace]
  have hu := aux s ∅ (by simp) (fun _ => i₀) (by simp [marks])
  simpa only [he,rename_id,AlgHom.id_apply] using hu

theorem Layer.place_perm (L : Layer h T) (a : Fin s → Fin k) (σ : Equiv.Perm (Fin k)) :
    rename σ (place a T) = place (σ ∘ a) T := by
  have he : σ ∘ Sum.elim id a = Sum.elim id (σ ∘ a) ∘ Sum.map σ (id : Fin s → Fin s) := by
    funext x
    cases x <;> rfl
  unfold place
  rw [rename_rename,he,← rename_rename,L.sym]

theorem Layer.place_reorder (L : Layer h T) (a : Fin s → Fin k) (σ : Equiv.Perm (Fin s)) :
    place (a ∘ σ) T = place a T := by
  have he : Sum.elim id (a ∘ σ) = Sum.elim id a ∘ Sum.map (id : Fin k → Fin k) σ := by
    funext x
    cases x <;> rfl
  unfold place
  rw [he,← rename_rename,L.symZ]

theorem Layer.one_ne {T : RPoly k 1} (L : Layer 0 T) (hn : T ≠ 0) (i : Fin k) :
    place (fun _ => i) T ≠ 0 := by
  intro hz
  apply hn
  apply L.ext
  intro a _
  have he : a = Equiv.swap i (a 0) ∘ (fun _ => i) := by
    funext t
    rw [show t = 0 from Subsingleton.elim _ _]
    simp
  rw [he,← L.place_perm,hz,map_zero]

end FQHEResearch.SingleHole
