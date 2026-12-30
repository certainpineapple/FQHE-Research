import FQHEResearch.ChargedB05Orbit
import FQHEResearch.ChargedB05Pure

/-! Paper II, B.12–B.15. Here N=q+1 and the physical flux is p*q+m.
The theorem counts only the two specified multiplets. -/

namespace FQHEResearch.Exciton
open JainA02PhysicalHilbert JainA02RelativeIdeal

variable {n p : ℕ} {g : ℕ → ℝ} {g₆ : ℝ}

abbrev EvenState (n p : ℕ) := H (2*n-1) (p*(2*n-1)+(n-1))
abbrev Directions (n : ℕ) := PairIndex (2*(n-2)) (2*(n-3))

noncomputable def excitons (n p : ℕ) : Directions n → P (2*n-1) :=
  orbit p (n-1) (2*(n-2)) (2*(n-3))
    (firstExciton p (n-1) (2*n-1)) (secondExciton p (n-1) (2*n-1))

noncomputable def classes (n p : ℕ) :=
  (ordinary p (n-1) (2*n-1)).mkQ ∘ excitons n p

structure TwoBranches (n p : ℕ) (g : ℕ → ℝ) (g₆ : ℝ) (x y : EvenState n p) : Prop where
  first : Multiplet p (n-1) (2*(n-2)) g g₆ (firstExciton p (n-1) (2*n-1)) x
  second : Multiplet p (n-1) (2*(n-3)) g g₆ (secondExciton p (n-1) (2*n-1)) y
  independent : LinearIndependent ℂ ((sector p (n-1) (2*n-1)).mkQ ∘
    family p (n-1) (2*(n-2)) (2*(n-3)) x y)
  physicalDimension : Module.finrank ℂ (Submodule.span ℂ (Set.range
    ((sector p (n-1) (2*n-1)).mkQ ∘ family p (n-1) (2*(n-2)) (2*(n-3)) x y))) = 4*n-8
  coherentZero : ∀ i, ∃ v : EvenState n p,
    polynomial _ _ v = excitons n p i ∧ ZeroMode p g g₆ v
  coherentIndependent : LinearIndependent ℂ (classes n p)
  dimension : Module.finrank ℂ (Submodule.span ℂ (Set.range (classes n p))) = 4*n-8

/-- B05. The two integral promotions give spins n−2 and n−3 at
N=2n, both in the kernel of the original sphere parent. The count
modulo the full two-level projection holds already on the B.15 rows. -/
theorem two_extra_branches (hn : 4 ≤ n) (hp : 1 ≤ p)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg₆ : 0 < g₆) :
    IntegralInput p (n-1) (rowsA p (n-1) (2*n-1)) ∧
    IntegralInput p (n-1) (rowsB p (n-1) (2*n-1)) ∧
    IntegralInput p (n-1) (rowsD p (n-1) (2*n-1)) ∧
    ∃ x y : EvenState n p, TwoBranches n p g g₆ x y := by
  obtain ⟨a,b,d⟩ := three_inputs (m:=n-1) (q:=2*n-1) p (by omega) (by omega)
  have hm : n-1+4 ≤ 2*n-1+1 := by omega
  have hq : 6 < 2*n-1+1 := by omega
  have hne : 2*(n-2) ≠ 2*(n-3) := by omega
  obtain ⟨x,hx⟩ := (first_peak hn hp).multiplet hp hm hq hg hg₆
  obtain ⟨y,hy⟩ := (second_peak hn hp).multiplet hp hm hq hg hg₆
  have hi : LinearIndependent ℂ (classes n p) := orbit_independent hp hm hx hy hne
  refine ⟨a,b,d,x,y,hx,hy,family_mod_independent hp hm hx.peak hy.peak hne,
    (family_dimension hp hm hx.peak hy.peak hne).trans (by omega),
    orbit_zero hp hm hq hg hg₆ hx hy,hi,?_⟩
  rw [finrank_span_eq_card hi,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

end FQHEResearch.Exciton
