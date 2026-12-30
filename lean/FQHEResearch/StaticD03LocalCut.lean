import FQHEResearch.StaticD03LocalMoment

/-! All intra-pole pairs of the chosen finite angular sector lie
inside the cutoff, on every allowed lift, not only on its LLL part. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter
noncomputable section

def cap (A B : ℕ) (q : Bool) := if q then A else B

theorem momentum_at (x : Chart.Pair) (q : Bool) : ∀ᶠ N : ℕ in atTop,
    momentum (pairAt N q x) = if q then momentum x else 2*(N+2) - momentum x := by
  filter_upwards [left_eventual x.1, left_eventual x.2] with N h₁ h₂
  have := mirror_deficit h₁.1
  have := mirror_deficit h₂.1
  cases q <;> simp only [pairAt, place, momentum, Bool.false_eq_true, if_false, if_true]
  omega

theorem mask_eventual (x : Chart.Pair) (q : Bool) : ∀ᶠ N : ℕ in atTop,
    maskPair N (pairAt N q x) = 1 := by
  filter_upwards [place_eventual q x.1, place_eventual q x.2] with N h₁ h₂
  exact if_pos ⟨h₁.1,h₂.1⟩

theorem keep_eventual (A B : ℕ) (q : Bool) (x : Chart.Pair)
    (hx : momentum x ≤ cap A B q) : ∀ᶠ N : ℕ in atTop,
    cut N A B true (momentum (pairAt N q x)) = 1 ∧
    axis N (momentum (pairAt N q x)) = q := by
  filter_upwards [momentum_at x q,eventually_ge_atTop (A+B+1)] with N hm hn
  rw [hm]
  cases q <;> simp only [cap, Bool.false_eq_true, if_true, if_false] at hx ⊢
  · have ht : retainedM N A B (2*(N+2) - momentum x) := Or.inr (by omega)
    simp [cut, axis, ht, show ¬ (2*(N+2) - momentum x ≤ N+2) by omega]
  · have ht : retainedM N A B (momentum x) := Or.inl hx
    simp [cut, axis, ht, show momentum x ≤ N+2 by omega]

theorem part_local (p A B : ℕ) (q : Bool) (x y : Chart.Pair)
    (hx : momentum x ≤ cap A B q) : ∀ᶠ N : ℕ in atTop,
    partK p N A B true (pairAt N q x) (pairAt N q y) = contact p x y (1/N) ∧
    partK p N A B false (pairAt N q x) (pairAt N q y) = 0 := by
  filter_upwards [matrix_eventual p q x y, mask_eventual x q, mask_eventual y q,
    keep_eventual A B q x hx, momentum_at x q, momentum_at y q,
    eventually_ge_atTop (momentum x + momentum y)] with N h h₁ h₂ hk hm hn hN
  have hd : cut N A B false (momentum (pairAt N q x)) = 0 := by
    have ht := hk.1
    unfold cut at ht ⊢
    cases he : decide (retainedM N A B (momentum (pairAt N q x))) <;> simp [he] at ht ⊢
  have he : momentum (pairAt N q x) = momentum (pairAt N q y) ↔ momentum x = momentum y := by
    rw [hm,hn]
    cases q <;> simp
    omega
  simp only [partK, selected, h₁, h₂, hk.1, hd, zero_mul, one_mul, physical, hk.2, h, he]
  split_ifs with hs
  · simp
  · simp [local_zero hs]

theorem momentum_bound {s d : ℕ} {u : Word s} (hu : Weight d u)
    {i j : Fin s} (hi : i ≠ j) : momentum (u i,u j) ≤ d+s := by
  rw [← sum_deficit hu]
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k => deficit (u k)) (Finset.subset_univ ({i,j} : Finset (Fin s)))
    (fun _ _ _ => Nat.zero_le _)
  simpa [momentum, hi] using h

end
end FQHEResearch.StaticD03.Sphere