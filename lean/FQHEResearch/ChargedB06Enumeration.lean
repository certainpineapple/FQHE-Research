import FQHEResearch.ChargedB06Minimum

/-! The search tree does not omit boundary tuples. Conversely every
visited leaf comes from an admissible exponent array. -/

namespace FQHEResearch.ChargedB06

variable {n f D l k lo d w b : ℕ}

theorem word_front (a : Fin (n+1) → ℕ) :
    word a = orb (a 0) + word (fun i : Fin n => a i.succ) := by
  rw [word, Fin.sum_univ_succ]
  rfl

private theorem mem_choices (g : ℕ → Set ℕ) (n : ℕ) :
    b ∈ choices (· ∪ ·) ∅ g n ↔ ∃ j < n, b ∈ g j := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    rw [choices, Set.mem_union, ih]
    constructor
    · rintro (h|⟨j,hj,h⟩)
      · exact ⟨n, Nat.lt_succ_self _, h⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨j,hj,h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he|hl
      · exact Or.inl (he ▸ h)
      · exact Or.inr ⟨j,hl,h⟩

theorem mem_partitions (hd : d ≤ D) :
    b ∈ partitions (· ∪ ·) ∅ (fun z => ({z} : Set ℕ)) f D l n k lo d w ↔
    ∃ a : Fin n → ℕ, Allowed f D l k lo d a ∧ w + word a = b := by
  induction n generalizing k lo d w with
  | zero =>
    by_cases he : d=0
    · simp [partitions, he, allowed_zero, word, eq_comm]
    · simp [partitions, he, allowed_zero]
  | succ n ih =>
    let y := start f D l n k lo d
    let z := min f (d/(n+1))
    rw [partitions]
    change b ∈ choices (· ∪ ·) ∅ (fun j =>
      partitions (· ∪ ·) ∅ (fun i => ({i} : Set ℕ)) f D l n (k+1) (y+j) (d-(y+j))
        (w + orb (y+j))) (z+1-y) ↔ _
    rw [mem_choices]
    constructor
    · rintro ⟨j,hj,hb⟩
      obtain ⟨a,ha,hw⟩ := (ih (by omega : d-(y+j) ≤ D)).mp hb
      refine ⟨Fin.cons (y+j) a, allowed_cons hd (Nat.le_add_right y j) (show y+j ≤ z by omega) ha, ?_⟩
      simpa only [word_front (Fin.cons (y+j) a), Fin.cons_zero, Fin.cons_succ,
        ← add_assoc] using hw
    · rintro ⟨a,ha,hw⟩
      obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
      let σ := Equiv.swap (0 : Fin (n+1)) i
      let v := a ∘ σ
      have hmin (j : Fin (n+1)) : v 0 ≤ v j := by
        simpa only [v, σ, Function.comp_apply, Equiv.swap_apply_left] using
          hi (σ j) (Finset.mem_univ _)
      obtain ⟨hl,hu,ht⟩ := (ha.perm σ).remove hd hmin
      change y ≤ v 0 at hl
      change v 0 ≤ z at hu
      refine ⟨v 0-y, by omega, ?_⟩
      dsimp only
      rw [Nat.add_sub_of_le hl]
      apply (ih (by omega)).mpr
      refine ⟨_,ht,?_⟩
      rw [add_assoc, ← word_front v, word_permute]
      exact hw

theorem mem_labels :
    b ∈ labels n f D l ↔ ∃ a : Fin n → ℕ, Allowed f D l 1 0 D a ∧ word a = b := by
  unfold labels
  rw [mem_partitions (by omega)]
  simp only [zero_add]

theorem word_mem_labels {a : Fin n → ℕ} (hn : n < 16) :
    word a ∈ labels n f D l ↔ Allowed f D l 1 0 D a := by
  rw [mem_labels]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨σ,hσ⟩ := word_injective_mod_perm hn he.symm
    exact hσ ▸ hv.perm σ
  · exact fun h => ⟨a,h,rfl⟩

end FQHEResearch.ChargedB06
