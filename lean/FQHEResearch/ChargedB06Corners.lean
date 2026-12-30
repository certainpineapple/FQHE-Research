import FQHEResearch.ChargedB06ChartRange
import FQHEResearch.ChargedB06Contact

/-! For the symmetric residual we can put the spectators first. Each
of the four corner samples then has a literal monomial interpretation. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal

variable {n f D p : ℕ}

def exponent (s : Fin n → ℕ) (i j : ℕ) : Fin (n+6) → ℕ :=
  Fin.append s ![0,0,2+i,4-i,5+j,7-j]

theorem word_corner (s : Fin n → ℕ) (i j : ℕ) :
    word (exponent s i j) = corner (word s) i j := by
  unfold word exponent corner
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  simp [Fin.sum_univ_succ, add_assoc]

noncomputable def readCorner (v : P (n+5)) (s : Fin n → ℕ) (i j : ℕ) :=
  coeff (Finsupp.equivFunOnFinite.symm (exponent s i j)) v

noncomputable def leadingTest (p : ℕ) (v : P (n+5)) (s : Fin n → ℕ) :=
  restored p (readCorner v s 0 0) (readCorner v s 0 1)
    (readCorner v s 1 0) (readCorner v s 1 1)

theorem leading_eq (p : ℕ) (hn : n+6 < 16) (s : Fin n → ℕ) {c : ℕ → ℂ}
    (hz : ∀ k ∉ labels (n+6) f D 0, c k = 0) :
    leadingTest p (chart (n+5) f c) s = contact p (word s) c := by
  have he (i j : ℕ) : readCorner (chart (n+5) f c) s i j = c (corner (word s) i j) := by
    rw [readCorner, chart_coeff hn hz]
    exact congrArg c (word_corner _ _ _)
  rw [leadingTest, he, he, he, he]
  rfl

def TestAll (p f D : ℕ) (v : P (n+5)) : Prop :=
  ∀ s : Fin n → ℕ, Allowed f (D-18) 0 1 0 (D-18) s → leadingTest p v s = 0

theorem sector_iff (hn : n+6 < 16) {c : ℕ → ℂ} (hc : c ∈ highest (n+6) f D) :
    c ∈ sector (n+6) f D p ↔ TestAll p f D (chart (n+5) f c) := by
  constructor
  · intro h s hs
    rw [leading_eq p hn s hc.1]
    exact h.2 _ (mem_labels.mpr ⟨s,hs,rfl⟩)
  · intro h
    refine ⟨hc, fun k hk => ?_⟩
    change k ∈ labels n f (D-18) 0 at hk
    obtain ⟨s,hs,rfl⟩ := mem_labels.mp hk
    rw [← leading_eq p hn s hc.1]
    exact h s hs

end FQHEResearch.ChargedB06
