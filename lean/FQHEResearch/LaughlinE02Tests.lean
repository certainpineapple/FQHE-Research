import FQHEResearch.LaughlinE02Labels
import FQHEResearch.LaughlinE02Inverse

/-! The two Hankel matrices. The short side uses orbitals 0 through
A−1. On the long side the last N orbitals suffice. -/

open MvPolynomial Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {N A B : ℕ}

def probe (R : Type) [CommRing R] (A k : ℕ) : MvPolynomial ℕ R :=
  if k < A then X k else 0

def series (N A k : ℕ) : Y := probe ℂ A (N-1-k)

def dual (N A k : ℕ) : Y :=
  if k ≤ N-1 then inverseSeq (series N A) (N-1-k) else 0

def U (N A : ℕ) : Sq N XY :=
  Matrix.of fun i j => probe Y A (i.val + j.val)

def V (N A : ℕ) : Sq N XY :=
  C.mapMatrix (southern N (series N A))

def T (N A : ℕ) : Sq N XY :=
  C.mapMatrix (changeTest N (series N A))

theorem V_entry (i j : Fin N) :
    V N A i j = C (dual N A (flux 2 N - (i.val+j.val))) := by
  change C (southern N (series N A) i j) = _
  simp only [southern, of_apply, dual, flux]
  split_ifs <;> first | omega | rfl | (congr 2; omega)

theorem T_entry (hA : A ≤ N-1) (i j : Fin N) :
    T N A i j = C ((if i.val + j.val = N-1 then 1 else 0) +
      probe ℂ A (i.val+j.val)) := by
  change C (changeTest N (series N A) i j) = _
  simp only [changeTest, of_apply, series, probe]
  split_ifs <;> first | omega | (simp only [add_zero, zero_add]; try congr 2 <;> omega)

theorem V_mul_T (N A : ℕ) : V N A * T N A = 1 := by
  rw [V, T, ← map_mul, inverse_hankel, map_one]

theorem mixed_change (e : Layout N a b) (A : ℕ) :
    mixed e (U N A * T N A) 1 =
      mixed e (U N A) (V N A) * C (C (parity (Fin.revPerm (n := N)))) := by
  conv_lhs => arg 3; rw [← V_mul_T N A]
  rw [mixed_mul, T, ← RingHom.map_det, change_det, parity, map_intCast, map_intCast]
  rfl

end FQHEResearch.Laughlin.Boson
