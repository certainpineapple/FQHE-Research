import FQHEResearch.ChargedF05DeletedOmegaMembership
import FQHEResearch.ChargedF05Exclude
import FQHEResearch.ChargedF05Small
import FQHEResearch.ChargedF05Limit

/-! F05. All retained-particle witness sizes and the literal
original orbital-window lower bound, with one common signed
number-conserving interaction across all sectors. -/
open MvPolynomial Filter
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows JainA08Occupation OrderJump

variable {n p k ℓ b : ℕ}

theorem all_witness (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∃ f : P (n+1), Statistics p f ∧ IsHomogeneous f (target p (n+2)) ∧
      (∀ d, firstCoeff d f ∈ U n p) ∧ f ∉ U (n+1) p := by
  by_cases h : n ≤ 4
  · exact small_witness (by omega) hn h
  obtain ⟨m,rfl,hm⟩ : ∃ m : ℕ, n=m+4 ∧ 1≤m := ⟨n-4,by omega,by omega⟩
  refine ⟨omega (m+3) p,omega_statistics _ _,omega_target _ _,?_,?_⟩
  · intro d
    exact Mark.deletedOmega_coeff (n:=m) hp hm d
  · exact omega_out (m+1) hp

/-- The exact W.1 finite threshold applies to every common signed
interaction selecting the physical window support, across all
particle-number sectors. -/
theorem all_window_orders (hp : 2 ≤ p) (he : Even p) (hk : shellSize p ℓ ≤ k)
    {c : Fin ℓ → ℂ} (hn : ∀ i, c i ≠ 0)
    {H : Interaction ℓ} (h : H.Selects b (scaled c (schmidt k p ℓ)))
    (a : ℕ) (ha : 3 ≤ a) (hm : a ≤ ℓ) (ht : threshold p a ≤ ℓ) :
    a ≤ b := by
  obtain ⟨n,rfl⟩ : ∃ n, a=n+2 := ⟨a-2,by omega⟩
  obtain ⟨f,hs,hg,hc,hout⟩ := all_witness (n:=n) hp (by omega)
  exact order_bound hp he hk hm ht hn h hs hg hc hout

/-- Original F05: each window is taken first, then a sufficiently
large closed shell. The conclusion holds for every admissible
sequence of common signed Hamiltonians, hence in particular for
the minimum admissible order. No upper growth hypothesis on b. -/
theorem original_window_liminf (hp : 2 ≤ p) (he : Even p)
    (shell order : ℕ → ℕ) (c : ∀ ℓ : ℕ, Fin ℓ → ℂ)
    (H : ∀ ℓ : ℕ, Interaction ℓ)
    (hk : ∀ᶠ ℓ in atTop, shellSize p ℓ ≤ shell ℓ)
    (hc : ∀ ℓ i, c ℓ i ≠ 0)
    (hSel : ∀ᶠ ℓ in atTop, (H ℓ).Selects (order ℓ)
      (scaled (c ℓ) (schmidt (shell ℓ) p ℓ))) :
    ((2 : ℝ) : EReal) ≤
      liminf (fun ℓ => (((order ℓ : ℝ) / Real.sqrt ℓ : ℝ) : EReal)) atTop := by
  apply ratio_liminf (p:=p) (order:=order) (by omega : 1 ≤ p)
  filter_upwards [hk,hSel] with ℓ hℓ hS
  intro a ha hm ht
  exact all_window_orders hp he hℓ (hc ℓ) hS a ha hm ht

end FQHEResearch.OrbitalWindow
