import FQHEResearch.StaticD03Product

/-! Integer certificates for the two local TK matrices. All finite sums
are checked by reduction and then transported to real coordinates. -/

namespace FQHEResearch.StaticD03.TK

def vec {n : ℕ} (l : List ℤ) (i : Fin n) := l.getD i.val 0

def mat {m n : ℕ} (l : List (List ℤ)) (i : Fin m) (j : Fin n) :=
  vec (l.getD i.val []) j

def isum : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + isum (fun i => f i.succ)

theorem cast_isum {n : ℕ} (f : Fin n → ℤ) :
    (isum f : ℝ) = ∑ i, (f i : ℝ) := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    rw [isum, Int.cast_add, ih, Fin.sum_univ_succ]

/-- A positive diagonal floor plus an exact weighted Gram factorization. -/
def certificate {n m : ℕ} (K : Fin n → Fin n → ℤ) (floor d : ℤ)
    (w : Fin m → ℤ) (R : Fin m → Fin n → ℤ) : Prop :=
  ∀ i j, d * (K i j - if i = j then floor else 0) =
    isum (fun k => w k * R k i * R k j)

instance {n m : ℕ} (K : Fin n → Fin n → ℤ) (floor d : ℤ)
    (w : Fin m → ℤ) (R : Fin m → Fin n → ℤ) :
    Decidable (certificate K floor d w R) := by
  unfold certificate
  infer_instance

noncomputable def matrix {n : ℕ} (K : Fin n → Fin n → ℤ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, (K i j : ℝ) * x j

noncomputable def quad {n : ℕ} (K : Fin n → Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * matrix K x i

end FQHEResearch.StaticD03.TK