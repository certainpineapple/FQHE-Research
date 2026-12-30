import FQHEResearch.StaticD03Parity
import Mathlib.Tactic.FinCases

/-! The degree obstruction to lifting a trimer (D.9) or the lower
relative-degree dimer (D.15) into the kernel of the full contact. -/

namespace FQHEResearch.StaticD03.Plane
open MvPolynomial JainDifferencePrime JainPrimePowersProduct
noncomputable section

def bars {n : ℕ} (s : Pattern n) : ℕ := ∑ i, if s i then 1 else 0

def Degree {n : ℕ} (d : ℕ) (F : Wave n) : Prop :=
  ∀ s, (F s).IsHomogeneous (d + bars s)

theorem zero_below {n k d : ℕ} {f g : P n}
    (hf : f.IsHomogeneous k) (hg : g.IsHomogeneous d) (hd : f ∣ g) (hlt : d < k) :
    g = 0 := by
  obtain ⟨q,rfl⟩ := hd
  ext e
  rw [coeff_zero]
  by_contra he
  obtain ⟨u,hu,v,_,rfl⟩ := Finset.mem_add.mp (support_mul _ _ (mem_support_iff.mpr he))
  have hk : u.degree = k := by
    by_contra h
    exact (mem_support_iff.mp hu) (hf.coeff_eq_zero h)
  exact he (hg.coeff_eq_zero (by rw [Finsupp.degree_add, hk]; omega))

def edge : Fin 3 → Fin 3 × Fin 3
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (1,2)

def factor (k : Fin 3) : P 3 := difference (edge k).1 (edge k).2

theorem edge_ne : ∀ k, (edge k).1 ≠ (edge k).2 := by decide

theorem three_factors {f : P 3} {k d : ℕ} (hf : f.IsHomogeneous d) (hlt : d < 3*k)
    (hd : ∀ i, factor i ^ k ∣ f) : f = 0 := by
  letI : NoZeroDivisors (P 3) := finiteMvPolynomial_noZeroDivisors ℂ 3
  letI : IsDomain (P 3) := (isDomain_iff_noZeroDivisors_and_nontrivial _).2
    ⟨inferInstance, inferInstance⟩
  have ht : (∏ i, factor i ^ k).IsHomogeneous (3*k) := by
    have h1 (i : Fin 3) : (factor i).IsHomogeneous 1 :=
      (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)
    simpa [Fin.sum_univ_three, show 3*k = k+k+k by omega] using IsHomogeneous.prod Finset.univ
      (fun i => factor i ^ k) (fun _ => 1*k) (fun i _ => (h1 i).pow k)
  apply zero_below ht hf _ hlt
  refine independent_prime_powers_product Finset.univ factor k f
    (fun i _ => difference_prime _ _ (edge_ne i)) ?_ (fun i _ => hd i)
  have h₁ : ∀ i j, i ≠ j → ¬ ((edge i).1 = (edge j).1 ∧ (edge i).2 = (edge j).2) := by decide
  have h₂ : ∀ i j, ¬ ((edge i).1 = (edge j).2 ∧ (edge i).2 = (edge j).1) := by decide
  exact fun i _ j _ h => distinct_difference_not_dvd _ _ _ _ (edge_ne i) (edge_ne j)
    (h₁ i j h) (h₂ i j)

/-- The all-bar coefficient has one more zero at every pair by exchange
parity. All other patterns already have degree below 3p. -/
theorem trimer_zero {l : ℕ} {F : Wave 3} (hs : Statistics l F)
    (hd : Degree (3*l) F) (hz : Zero l F) : F = 0 := by
  funext s
  have hb : bars s ≤ 3 ∧ (bars s = 3 → ∀ i j, s i = s j) := by
    simp only [bars, Fin.sum_univ_three]
    constructor
    · split_ifs <;> omega
    · intro h
      have he : ∀ i, s i = true := by
        intro i
        fin_cases i <;> simp only <;> split_ifs at h <;> first | assumption | omega
      exact fun i j => (he i).trans (he j).symm
  by_cases h : bars s = 3
  · exact three_factors (k := l+2) (hd s) (by omega) fun i =>
      equal_bars hs (edge_ne i) (hz _ _ (edge_ne i)) s (hb.2 h _ _)
  · exact three_factors (k := l+1) (hd s) (by omega) fun i =>
      pair_factor hs (edge_ne i) (hz _ _ (edge_ne i)) s

theorem dimer_zero {j : ℕ} {F : Wave 2} (hs : Statistics (j+2) F)
    (hd : Degree j F) (hz : Zero (j+2) F) : F = 0 := by
  funext s
  have hb : bars s ≤ 2 := by
    simp only [bars, Fin.sum_univ_two]
    split_ifs <;> omega
  have hn : (0 : Fin 2) ≠ 1 := by decide
  have h : (difference (R := ℂ) (0 : Fin 2) 1).IsHomogeneous 1 :=
    (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)
  exact zero_below (h.pow (j+2+1)) (hd s) (pair_factor hs hn (hz _ _ hn) s) (by omega)

end
end FQHEResearch.StaticD03.Plane