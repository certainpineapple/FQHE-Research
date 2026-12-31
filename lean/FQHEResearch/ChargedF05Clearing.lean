import FQHEResearch.ChargedF05ReadBoundary

/-! Remove the common factor Q^(2p−1) in each singleton variable
before integrating. No division of multivariate polynomials is used. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows JainA05RowSweep JainA02OperatorDeterminant

variable {n p : ℕ}

def Q (i : Fin (n+1)) : P n := X i * (X i-1)

def block (e : ℕ) (l : List (Fin (n+1))) : P n := (l.map fun i => Q i ^ e).prod

def actRow (p : ℕ) (r : Row) (i : Fin (n+1)) (f : P n) : P n :=
  chargedLiftRow i r.1 * Q i * f + chargedLiftRow i r.2 *
    ((↑(2*p : ℕ) : P n) * chargedPartial i (Q i) * f + Q i * chargedPartial i f)

def rows (p : ℕ) (r : Fin (n+1) → Row) : List (Fin (n+1)) → P n → P n
  | [], f => f
  | i :: l, f => actRow p (r i) i (rows p r l f)

theorem Q_off {i j : Fin (n+1)} (h : j ≠ i) : chargedPartial i (Q j) = 0 := by
  have hone : chargedPartial i 1 = 0 := by simpa using chargedPartial_C i 1
  simp [Q,chargedPartial_mul,chargedPartial_sub,chargedPartial_X,h,hone]

theorem block_off (e : ℕ) {i : Fin (n+1)} {l : List (Fin (n+1))} (h : i ∉ l) :
    chargedPartial i (block e l) = 0 := by
  induction l with
  | nil => simpa [block] using chargedPartial_C i 1
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    change chargedPartial i (Q j ^ e * block e l) = 0
    rw [chargedPartial_mul,chargedB01Partial_pow,Q_off (Ne.symm h.1),ih h.2]
    ring

theorem single_clear (hp : 1 ≤ p) (i : Fin (n+1)) (r : Row) (f : P n) :
    chargedRowAt i r.1 r.2 (Q i ^ (2*p) * f) = Q i ^ (2*p-1) * actRow p r i f := by
  rw [chargedRowAt,chargedPartial_mul,chargedB01Partial_pow,actRow,
    show Q i ^ (2*p) = Q i ^ (2*p-1) * Q i by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  ring

theorem sweep_front (r : Fin (n+1) → Row) {i : Fin (n+1)} {l : List (Fin (n+1))}
    (h : i ∉ l) (e : ℕ) (f : P n) :
    sweep (fun j => localRow (r j) j) l (Q i ^ e * f) =
      Q i ^ e * sweep (fun j => localRow (r j) j) l f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [sweep,sweep,ih h.2,localRow_apply,localRow_apply,chargedRowAt_mul_independent]
    rw [chargedB01Partial_pow,Q_off h.1,mul_zero]

theorem sweep_clear (hp : 1 ≤ p) (r : Fin (n+1) → Row) (l : List (Fin (n+1)))
    (hl : l.Nodup) (f : P n) :
    sweep (fun j => localRow (r j) j) l (block (2*p) l * f) =
      block (2*p-1) l * rows p r l f := by
  induction l with
  | nil => simp [block,sweep,rows]
  | cons i l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    have hb (e) : block e (i :: l) = Q i ^ e * block e l := rfl
    rw [hb,hb,rows,sweep,mul_assoc,sweep_front r hn,ih ht,mul_left_comm,localRow_apply,
      chargedRowAt_mul_independent _ _ _ _ _ (block_off _ hn),single_clear hp]
    ring

end FQHEResearch.OrbitalWindow
