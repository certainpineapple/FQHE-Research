import FQHEResearch.JainA06ResidualLines

/-! §13. Lower-body constraints at the original parameter p, and
their exact reduction after removing the common Vandermonde power. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02GlobalRaise JainA02PhysicalDelta JainA02DeltaRelativeMinimum
open JainA02TargetClusterOrder JainA02AlgebraicZeroUpper

variable {n p d : ℕ} {f : P n}

def ProperOrders (p : ℕ) (f : P n) : Prop :=
  ∀ S : Finset (Fin (n+1)), 2 ≤ S.card → S.card ≤ n → S.card ≤ 5 →
    ∀ o ∈ S, f ∈ relativeIdeal o S (cutoff p S.card)

structure Before (p : ℕ) (f : P n) : Prop where
  stats : Statistics p f
  proper : ProperOrders p f

theorem pair_division (hn : 2 ≤ n) (hb : Before p f) :
    ∃ g : P n, f = Delta n^(p-1)*g := by
  apply Delta_dvd_from_relative_pairs
  intro i j hij
  have hc : ({i,j} : Finset _).card = 2 := by simp [hij]
  simpa [cutoff,hc] using hb.proper {i,j} (by omega) (by omega) (by omega) i (by simp)

theorem residual_peak (hp : 1 ≤ p) (hn : 2 ≤ n) (hb : Before p f)
    (hne : f ≠ 0) (hr : globalRaise f = 0) (hd : IsHomogeneous f d) :
    ∃ (g : P n) (m : ℕ), f = Delta n^(p-1)*g ∧ g ≠ 0 ∧
      d = (n+1).choose 2*(p-1)+m ∧ SymPeak g m ∧
      (3 ≤ n → Clusters g 3 2) ∧ (4 ≤ n → Clusters g 4 6) := by
  obtain ⟨g,hg⟩ := pair_division hn hb
  rw [hg] at hne hr hd
  obtain ⟨m,hm,hmd⟩ := homogeneous_division hd hne (Delta_grade n _)
  rw [globalRaise_mul,Delta_raising,zero_mul,zero_add] at hr
  refine ⟨g,m,hg,right_ne_zero_of_mul hne,hm,
    ⟨quotient_symmetric _ _ _ _ hg hb.stats,
      (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ (Delta_ne _)),hmd⟩,?_,?_⟩
  all_goals
    intro h S o hS ho
    have hx := quotient_relative_order S o ho _ _ hg
      (hb.proper S (by omega) (by omega) (by omega) o ho)
    rw [hS] at hx
    norm_num [cutoff,Nat.choose] at hx
    convert hx using 2
    omega

noncomputable def residual : (n : ℕ) → P n
  | 3 => U4
  | 4 => U5
  | _ => 1

noncomputable def column (p n : ℕ) := Delta n^(p-1) * residual n

/-- n counts the particles after the first. -/
def deficit (p n : ℕ) := if n = 2 then 3*p-3 else if n = 3 then 6*p-2 else 10*p

theorem column_line (hp : 1 ≤ p) (hn : 2 ≤ n) (hu : n ≤ 4) (hb : Before p f)
    (hne : f ≠ 0) (hr : globalRaise f = 0) (hd : IsHomogeneous f d)
    (hcut : d < cutoff p (n+1)) :
    d = deficit p n ∧ ∃ a : ℂ, f = C a * column p n := by
  obtain ⟨g,m,hg,hne',he,h,h3,h4⟩ := residual_peak hp hn hb hne hr hd
  interval_cases n <;> norm_num [cutoff,deficit,Nat.choose] at he hcut ⊢
  · obtain ⟨hm,a,ha⟩ := three_line h hne' (by omega)
    refine ⟨by omega,a,?_⟩
    rw [hg,ha,column,mul_left_comm]
    rfl
  · obtain ⟨hm,a,ha⟩ := four_line h hne' (by omega) (h3 (by decide))
    refine ⟨by omega,a,?_⟩
    rw [hg,ha,column,mul_left_comm]
    rfl
  · obtain ⟨hm,a,ha⟩ := five_line h hne' (by omega) (h3 (by decide)) (h4 (by decide))
    refine ⟨by omega,a,?_⟩
    rw [hg,ha,column,mul_left_comm]
    rfl

end FQHEResearch.JainA06
