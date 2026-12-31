import FQHEResearch.ChargedF05Diagonals

/-! W.F. The cleared readout is a sum of Jacobi derivatives in
individual variables, with primitives vanishing at each collision. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows JainA05RowPermutation
open JainA05RowSweep JainA02OperatorDeterminant JainDifferencePrime

variable {p n : ℕ}

def jacobi (p : ℕ) (i : Fin (n+1)) (H : P n) :=
  Q i * (C (beta p) * chargedPartial i (Q i) * H + Q i * chargedPartial i H)

def exactSpan (n p : ℕ) : Submodule ℂ (P n) :=
  Submodule.span ℂ {f | ∃ i, ∃ H : P n,
    (∀ j, i ≠ j → difference i j ∣ H) ∧ f = jacobi p i H}

theorem lift_quad (i : Fin (n+1)) : chargedLiftRow i quad = Q i := by
  simp [chargedLiftRow,quad,Polynomial.eval₂_pow,Q]
  ring

theorem jacobi_exact (p j : ℕ) (i : Fin (n+1)) (H : P n) :
    actRow p (exactRow p j) i H = jacobi p i (X i ^ j * H) := by
  have h₀ : chargedLiftRow i (Polynomial.X ^ j) = X i ^ j := by
    simp [chargedLiftRow,Polynomial.eval₂_pow]
  have h₁ : chargedLiftRow i (quad * Polynomial.X^j) = Q i * X i^j := by
    rw [← lift_quad,← h₀]; simp [chargedLiftRow,Polynomial.eval₂_mul]
  have h₂ : chargedLiftRow i (exactRow p j).1 = chargedPartial i (Q i * X i^j) -
      C (c p+1) * chargedPartial i (Q i) * X i^j := by
    rw [← h₁,← lift_quad,← h₀,chargedPartial_lift_same,chargedPartial_lift_same]
    simp [exactRow,chargedLiftRow,Polynomial.eval₂_mul]
  rw [actRow,h₂,show (exactRow p j).2 = quad*Polynomial.X^j from rfl,h₁,
    chargedPartial_mul,jacobi,chargedPartial_mul,beta]
  simp only [map_sub,map_add,map_mul,map_one,map_ofNat,map_natCast,Nat.cast_mul,Nat.cast_ofNat]
  ring

def common (n p : ℕ) := block (2*p-1) (List.finRange (n+1))

theorem sweep_exact (hp : 2 ≤ p) (r : Fin (n+1) → Row) (i : Fin (n+1))
    (j : ℕ) (hr : r i = exactRow p j) :
    ∃ H ∈ exactSpan n p, sweepRows (input p) r = common n p * H := by
  let l := (List.finRange (n+1)).erase i
  have h : (List.finRange (n+1)).Perm (i::l) := List.perm_cons_erase (by simp)
  have hd := h.nodup_iff.mp (List.nodup_finRange _)
  have he (e : ℕ) : block e (i::l) = block e (List.finRange (n+1)) :=
    (h.symm.map _).prod_eq
  let G := rows p r l (chargedVandermonde ^ p)
  refine ⟨jacobi p i (X i^j * G),Submodule.subset_span ⟨i,_,?_,rfl⟩,?_⟩
  · intro a ha
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    exact dvd_mul_of_dvd_right (diagonal_primitive hp r l ht i a ha hn).1 _
  · have hin : input p = block (2*p) (i::l) * (chargedVandermonde : P n)^p := by
      rw [he,input,block,← Fin.prod_univ_def]
      rfl
    rw [sweepRows_apply,sweep_perm r h,hin,sweep_clear (by omega) r _ hd,
      he,rows,hr,jacobi_exact]
    rfl

end FQHEResearch.OrbitalWindow
