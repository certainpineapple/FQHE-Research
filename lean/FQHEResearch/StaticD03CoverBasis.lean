import FQHEResearch.StaticD03Cover

/-! All allowed changes of the five-body lift are represented by the
free index set. Forbidden words have identically vanishing rows. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Equiv
noncomputable section

variable {l d e N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : Plane.P 3} {g : Plane.P 2} (A : Sector l d f ι) (B : Sector l e g κ)

theorem core_cover (w : Five → Orb) (hw : legal N w) (ha : admitted (l+1) w)
    (hc : core (N+2) (d+3) (e+2) (ledger w)) :
    ∃ a : ι × κ, ∃ σ : Perm Five, inside A B N a ∘ σ = w := by
  obtain ⟨x,z,σ,hx,hz,he⟩ := reorder hw ha hc
  obtain ⟨i,τ,rfl⟩ := A.basis.complete x hx
  obtain ⟨j,ρ,rfl⟩ := B.basis.complete z hz
  have hh : inside A B N (i,j) ∘ bothPerm (τ,ρ) = w ∘ σ := by
    rw [← he]
    funext k
    cases k <;> rfl
  refine ⟨(i,j), bothPerm (τ,ρ) * σ⁻¹,?_⟩
  funext k
  have ht := congrFun hh (σ.symm k)
  simpa [Perm.mul_apply] using ht

theorem lift_cover (w : Five → Orb) (hw : legal N w) (ha : admitted (l+1) w)
    (hh : high w) :
    ∃ a : Labels ι κ N d e, ∃ σ : Perm Five, globalWord A B N a ∘ σ = w := by
  by_cases hc : core (N+2) (d+3) (e+2) (ledger w)
  · obtain ⟨a,σ,h⟩ := core_cover A B w hw ha hc
    exact ⟨.inl a,σ,h⟩
  · exact ⟨.inr ⟨w,hw,hc,hh⟩,1,rfl⟩

theorem fullEntry_perm (p N : ℕ) (x y : Five → Orb) (σ : Perm Five) :
    fullEntry p N x (y ∘ σ) = character p σ * fullEntry p N x y := by
  simp only [fullEntry, entry, occupation_eq _ (labelled_invariant _ _), signedSum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  change _ = character p σ * (character p (σ * τ) * _)
  rw [character_mul, ← mul_assoc, ← mul_assoc, character_sq, one_mul]
  rfl

theorem forbidden (p N : ℕ) (x y : Five → Orb) (hy : ¬ admitted p y) :
    fullEntry p N x y = 0 := by
  unfold admitted at hy
  push_neg at hy
  obtain ⟨σ,hσ,hs⟩ := hy
  have h := fullEntry_perm p N x y σ
  rw [hσ] at h
  exact (mul_eq_zero.mp (show (character p σ-1) * fullEntry p N x y = 0 by
    rw [sub_mul, one_mul, ← h, sub_self])).resolve_left (sub_ne_zero.mpr hs)

end
end FQHEResearch.StaticD03.Sphere