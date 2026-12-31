import FQHEResearch.ChargedF05Raise

/-! Recovering all labelled columns of a homogeneous disk vector from
high-only columns at a bounded additional degree. The bound depends
on the fixed orbital window, independently of the number of spectators. -/

open MvPolynomial Function
namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA05LocalRows
open JainA08Occupation JainA05Alternant

variable {n q m ℓ p t T : ℕ} {e : Layout (n+1) m q} {f : P n} {d : Fin q → ℕ}

theorem low_le (hp : 2 ≤ p) (hev : Even p) (hf : f ∈ U n p)
    (h : column ℓ e d f ≠ 0) : low ℓ d ≤ ℓ := by
  obtain ⟨x,hx⟩ := column_ne e d h
  have hi := fermion_injective (by omega) hev (U_statistics (by omega) hf) hx
  apply low_bound
  intro i j hij
  apply Sum.inl_injective (β:=Fin m)
  apply e.symm.injective
  apply hi
  rwa [join_out,join_out]

def allowance (ℓ : ℕ) := ℓ * start ℓ ℓ

theorem recover_column (hp : 2 ≤ p) (hev : Even p)
    (A : Submodule ℂ (State ℓ m))
    (high : ∀ t ≤ T, ∀ f ∈ U n p, IsHomogeneous f t →
      ∀ d : Fin q → ℕ, (∀ i, ℓ ≤ d i) → column ℓ e d f ∈ A)
    (hf : f ∈ U n p) (hg : IsHomogeneous f t) (ht : t + allowance ℓ ≤ T)
    (d : Fin q → ℕ) : column ℓ e d f ∈ A := by
  let W := q * (T^2 + 2*correction ℓ ℓ)
  suffices ∀ a b : ℕ, ∀ t, ∀ f ∈ U n p, IsHomogeneous f t → ∀ d : Fin q → ℕ,
      low ℓ d = a → W - score ℓ d = b → t + a * start ℓ ℓ ≤ T → column ℓ e d f ∈ A by
    by_cases hz : column ℓ e d f = 0
    · rw [hz]; exact A.zero_mem
    exact this _ _ t f hf hg d rfl rfl ((Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (low_le hp hev hf hz)) t).trans ht)
  intro a
  induction a using Nat.strong_induction_on with
  | h a outer =>
    intro b
    induction b using Nat.strong_induction_on with
    | h b inner =>
      intro u g hU hu D ha hb ht'
      by_cases hz : column ℓ e D g = 0
      · rw [hz]; exact A.zero_mem
      have huT : u ≤ T := by omega
      by_cases hall : ∀ i, ℓ ≤ D i
      · exact high _ huT _ hU hu D hall
      push_neg at hall
      obtain ⟨i,hi⟩ := hall
      obtain ⟨S,hs,hmax,h₁,h₂,hole⟩ := choose_shift hp hU hz i hi
      refine isolate_column A i hi hs h₁ h₂ hole ?_ ?_
      · have hl := low_raise D i hi hs
        rw [ha] at hl
        refine outer _ (show low ℓ (update D i (S+D i)) < a by omega) _ _
          (raised S g) (raised_mem (by omega) hU _) (raised_grade hu _) _ rfl rfl ?_
        rw [← hl,Nat.succ_mul] at ht'
        omega
      · intro d' h'
        rcases h' with hl | ⟨hl,hw⟩
        · rw [ha] at hl
          exact outer _ hl _ u g hU hu d' rfl rfl ((Nat.add_le_add_left
            (Nat.mul_le_mul_right _ hl.le) u).trans ht')
        · by_cases h0 : column ℓ e d' g = 0
          · rw [h0]; exact A.zero_mem
          have hw' : score ℓ d' ≤ W := score_bound (fun j => (column_bound e d' hu h0 j).trans huT)
          exact inner _ (show W-score ℓ d' < b by omega) u g hU hu d'
            (hl.trans ha) rfl ht'

end FQHEResearch.OrbitalWindow
