import FQHEResearch.PairedH03Series
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The coefficient space for an arbitrary product of partition denominators. -/
noncomputable section
namespace FQHEResearch.PairedH03
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def mass (w : I → ℕ) (e : I →₀ ℕ) := ∑ i, e i * w i

def ratios (w : I → ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => d i / w i

def divisible (w : I → ℕ) (n : ℕ) :=
  (finsuppAntidiag (univ : Finset I) n).filter fun d => ∀ i, d i % w i = 0

def weights (w : I → ℕ) (n : ℕ) := (divisible w n).image (ratios w)

variable {w : I → ℕ} {n : ℕ}

theorem recover {d : I →₀ ℕ} (h : d ∈ divisible w n) (i : I) :
    ratios w d i * w i = d i := by
  change d i / w i * w i = d i
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ((mem_filter.mp h).2 i))

theorem ratios_inj (w : I → ℕ) (n : ℕ) :
    Set.InjOn (ratios w) (divisible w n) := by
  intro x hx y hy h
  ext i
  rw [← recover hx i,h,recover hy]

theorem mem_weights (hw : ∀ i, 0 < w i) (e : I →₀ ℕ) :
    e ∈ weights w n ↔ mass w e = n := by
  rw [weights, mem_image]
  constructor
  · rintro ⟨d,hd,rfl⟩
    unfold mass
    simp only [recover hd]
    exact (mem_finsuppAntidiag.mp (mem_filter.mp hd).1).1
  · intro h
    let d : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => e i * w i
    refine ⟨d,mem_filter.mpr ⟨mem_finsuppAntidiag.mpr ⟨h,subset_univ _⟩,?_⟩,?_⟩
    · intro i
      change e i * w i % w i = 0
      simp
    · ext i
      exact Nat.mul_div_cancel _ (hw i)

theorem weights_card (w : I → ℕ) (n : ℕ) :
    (weights w n).card = PowerSeries.coeff ℕ n (∏ i, multiples (w i)) := by
  rw [weights,card_image_of_injOn (ratios_inj _ _), PowerSeries.coeff_prod]
  rw [divisible,show ∀ s : Finset (I →₀ ℕ), s.card = ∑ _d ∈ s, (1:ℕ) from by simp,sum_filter]
  apply sum_congr rfl
  intro d _
  simp only [multiples, PowerSeries.coeff_mk]
  split
  · rename_i h
    simp [h]
  · rename_i h
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

def block (n : ℕ) (i : Fin n) := i.val + 1

theorem block_prod (n : ℕ) : (∏ i : Fin n, multiples (block n i)) = parts n := by
  induction n with
  | zero => simp [parts]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc,parts,← ih]
    rfl

end FQHEResearch.PairedH03
