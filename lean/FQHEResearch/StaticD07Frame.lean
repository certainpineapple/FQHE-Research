import FQHEResearch.StaticD03Poles

/-! A change of Slater representatives is a signed permutation.
The construction works also for repeated bosonic orbitals. -/

namespace FQHEResearch.StaticD07
open StaticD03 StaticD03.Chart
noncomputable section

variable {s l d : ℕ} {ι κ : Type} {u : ι → Word s} {v : κ → Word s}

structure Frame (u : ι → Word s) (v : κ → Word s) where
  index : ι ≃ κ
  perm : ι → Equiv.Perm (Fin s)
  aligned : ∀ i, v (index i) ∘ perm i = u i

namespace Frame

theorem exists_of_basis (hu : Chart.Basis l d u) (hv : Chart.Basis l d v) :
    Nonempty (Frame u v) := by
  have h (i) : ∃ j, ∃ σ : Equiv.Perm (Fin s), v j ∘ σ = u i :=
    hv.complete _ ⟨hu.degree i, fun σ hσ => (hu.separated i i σ hσ).2⟩
  choose f σ hσ using h
  have hf : Function.Bijective f := by
    constructor
    · intro i j e
      refine (hu.separated i j ((σ i)⁻¹ * σ j) ?_).1
      rw [← hσ i, ← hσ j, e]
      funext k
      simp
    · intro j
      obtain ⟨i,τ,hτ⟩ := hu.complete (v j)
        ⟨hv.degree j, fun π hπ => (hv.separated j j π hπ).2⟩
      refine ⟨i, (hv.separated _ _ (σ i * τ) ?_).1⟩
      rw [← hσ i] at hτ
      exact hτ
  exact ⟨Equiv.ofBijective f hf, σ, hσ⟩

theorem sign_mul (p : ℕ) (σ τ : Equiv.Perm (Fin s)) :
    exchange p (σ * τ) = exchange p σ * exchange p τ := by
  simp [exchange, mul_pow]

theorem sign_sq (p : ℕ) (σ : Equiv.Perm (Fin s)) : exchange p σ ^ 2 = 1 := by
  unfold exchange
  rw [pow_right_comm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

variable (e : Frame u v)

def pull (p : ℕ) (x : κ → ℝ) : ι → ℝ := fun i => x (e.index i) * exchange p (e.perm i)

theorem low (i : ι) : i ∈ lowest u ↔ e.index i ∈ lowest v := by
  change (∀ k, (u i k).1 = false) ↔ ∀ k, (v (e.index i) k).1 = false
  rw [← e.aligned i]
  constructor
  · intro h k
    simpa using h ((e.perm i).symm k)
  · exact fun h k => h _

theorem repetition (i : ι) : repetitions (u i) = repetitions (v (e.index i)) := by
  rw [← e.aligned i]
  generalize v (e.index i) = w
  generalize e.perm i = σ
  unfold repetitions
  apply Fintype.card_congr
  refine (MulAut.conj σ).toEquiv.subtypeEquiv (fun π => ?_)
  change (w ∘ σ) ∘ π = w ∘ σ ↔ w ∘ (σ * π * σ⁻¹) = w
  constructor
  · intro h
    funext k
    simpa using congrFun h (σ.symm k)
  · intro h
    funext k
    simpa using congrFun h (σ k)

theorem metric_eq (t : ℝ) (i : ι) : metric (u i) t = metric (v (e.index i)) t := by
  rw [metric, metric, e.repetition, ← e.aligned i]
  congr 1
  exact Equiv.prod_comp (e.perm i) (fun j => normSq (v (e.index i) j) t)

end Frame
end
end FQHEResearch.StaticD07
