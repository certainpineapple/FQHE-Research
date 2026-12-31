import FQHEResearch.JainK01Expansion

/-! Appendix A2. A strict displacement gap forces a permutation
attaining the least partial degree to preserve both blocks. -/

open Equiv
namespace FQHEResearch.JainK01Blocks

abbrev Split (m n t : ℕ) := (Fin m ⊕ Fin n) ≃ Fin t
abbrev Order (t : ℕ) := Perm (Fin t)

variable {m n t : ℕ} (e : Split m n t)

def left := (e ∘ Sum.inl : Fin m → Fin t)
def right := (e ∘ Sum.inr : Fin n → Fin t)

def join (p : Order m × Order n) : Order t := e.permCongr (Perm.sumCongr p.1 p.2)

theorem join_inj : Function.Injective (join e) :=
  e.permCongr.injective.comp Perm.sumCongrHom_injective

theorem join_left (p : Order m × Order n) (i : Fin m) :
    join e p (left e i) = left e (p.1 i) := by
  simp [join,left,permCongr_apply]

theorem join_right (p : Order m × Order n) (i : Fin n) :
    join e p (right e i) = right e (p.2 i) := by
  simp [join,right,permCongr_apply]

theorem join_of_maps (σ : Order t) (h : ∀ i, ∃ j, left e j = σ (left e i)) :
    σ ∈ Set.range (join e) := by
  have hm : Set.MapsTo (e.permCongr.symm σ) (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := h i
    exact ⟨j, e.eq_symm_apply.mpr hj⟩
  obtain ⟨p,hp⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
  exact ⟨p,e.permCongr.eq_symm_apply.mp hp⟩

def Gap (c : Fin t → ℤ) (d : ℤ) : Prop :=
  (∀ i, c (left e i) ≤ d) ∧ (∀ j, d < c (right e j))

theorem parts (f : Fin t → ℤ) :
    ∑ i, f i = (∑ i, f (left e i)) + ∑ i, f (right e i) := by
  rw [← e.sum_comp f,Fintype.sum_sum_type]
  rfl

theorem minimum {c : Fin t → ℤ} {d : ℤ} (hc : Gap e c d) (σ : Order t) :
    (∑ i, c (left e i)) ≤ (∑ i, c (σ (left e i))) ∧
    ((∑ i, c (left e i)) = (∑ i, c (σ (left e i))) → σ ∈ Set.range (join e)) := by
  let g := fun i => min (c i) d
  have hl (i) : g (left e i) = c (left e i) := min_eq_left (hc.1 i)
  have hr (i) : g (right e i) = d := min_eq_right (hc.2 i).le
  have he := Equiv.sum_comp σ g
  rw [parts e (fun i => g (σ i)),parts e g] at he
  simp only [hl,hr] at he
  have hb : ∑ i, g (σ (right e i)) ≤ ∑ _ : Fin n, d :=
    Finset.sum_le_sum fun _ _ => min_le_right _ _
  have ha : ∑ i, g (σ (left e i)) ≤ ∑ i, c (σ (left e i)) :=
    Finset.sum_le_sum fun _ _ => min_le_left _ _
  refine ⟨by omega,fun h => join_of_maps e σ fun i => ?_⟩
  obtain ⟨j|j,hj⟩ := e.surjective (σ (left e i))
  · exact ⟨j,hj⟩
  · have hg : (∑ l, g (σ (left e l))) < ∑ l, c (σ (left e l)) := by
      apply Finset.sum_lt_sum (fun _ _ => min_le_left _ _)
      refine ⟨i,Finset.mem_univ _,?_⟩
      rw [← hj]
      exact lt_of_le_of_lt (min_le_right _ _) (hc.2 j)
    omega

end FQHEResearch.JainK01Blocks
