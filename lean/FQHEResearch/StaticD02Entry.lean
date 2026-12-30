import FQHEResearch.StaticD02ColorSum

/-! The 2×2 antiholomorphic slice with all spectator coordinates left free. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

def spectators (e : Pair n) := (Finset.univ.erase e.val.1).erase e.val.2

def weight {A : Type*} [One A] (x : A) (b : Fin 2) := if b = 0 then 1 else x

def slice (T : Table n m) (e : Pair n) (z y : Fin n → ℂ) (β : Color n) : ℂ :=
  MvPolynomial.eval (z ∘ collapse e) (component T β) *
    ∏ i ∈ spectators e, weight (y i) (β i)

def entry (T : Table n m) (e : Pair n) (z y : Fin n → ℂ) (a b : Fin 2) : ℂ :=
  ∑ β : Color n, if β e.val.1 = a ∧ β e.val.2 = b then slice T e z y β else 0

theorem spectator_ne {e : Pair n} {i : Fin n} (h : i ∈ spectators e) :
    i ≠ e.val.1 ∧ i ≠ e.val.2 :=
  ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1, (Finset.mem_erase.mp h).1⟩

theorem prod_pair {A : Type*} [CommMonoid A] (f : Fin n → A) (e : Pair n) :
    ∏ i, f i = f e.val.1 * f e.val.2 * ∏ i ∈ spectators e, f i := by
  unfold spectators
  rw [mul_assoc, Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨e.prop.ne',Finset.mem_univ _⟩),
    Finset.mul_prod_erase _ f (Finset.mem_univ _)]

theorem entry_symmetric (T : Table n m) (ht : T ∈ sector 1 n m)
    (e : Pair n) (z y : Fin n → ℂ) : entry T e z y 0 1 = entry T e z y 1 0 := by
  let σ := Equiv.swap e.val.1 e.val.2
  have hs : relabel σ T = T := by
    simpa using (sector_iff T).mp ht _ _ e.prop.ne
  have hz : z ∘ collapse e ∘ σ = z ∘ collapse e := by
    funext i
    by_cases h₁ : i = e.val.1
    · simp [h₁, σ, collapse_eq]
    by_cases h₂ : i = e.val.2
    · simp [h₂, σ, collapse_eq]
    simp [σ, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have he (β : Color n) : slice T e z y β = slice T e z y (β ∘ σ) := by
    unfold slice
    congr 1
    · rw [eval_component, eval_component]
      conv_lhs => rw [← hs, expand_relabel]
      rw [Function.comp_assoc, hz]
      rfl
    · exact Finset.prod_congr rfl fun i hi => by
        rw [Function.comp_apply, show σ i = i from
          Equiv.swap_apply_of_ne_of_ne (spectator_ne hi).1 (spectator_ne hi).2]
  apply Fintype.sum_equiv (reindex σ (Fin 2))
  intro β
  change (if β e.val.1 = 0 ∧ β e.val.2 = 1 then slice T e z y β else 0) = if (β ∘ σ) e.val.1 = 1 ∧ (β ∘ σ) e.val.2 = 0 then
    slice T e z y (β ∘ σ) else 0
  rw [← he]
  simp [σ, and_comm]

theorem entry_spectators (T : Table n m) (e : Pair n) (z y y' : Fin n → ℂ)
    (h : ∀ i ∈ spectators e, y i = y' i) (a b : Fin 2) :
    entry T e z y a b = entry T e z y' a b := by
  apply Finset.sum_congr rfl
  intro β _
  split_ifs
  · unfold slice
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [h i hi]
  · rfl

end
end FQHEResearch.StaticD02
