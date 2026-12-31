import FQHEResearch.ChargedB09Functional

/-! Integer pivot witnesses for a contact kernel. The sum is taken
before testing contacts, allowing cancellation between two shells. -/

namespace FQHEResearch.ChargedB09

def atRow (m : MatrixRows) (i : ℕ) : Row := m[i]?.getD []

def evaluate {K : Type*} [CommRing K] (n : ℕ) (m : MatrixRows) (x : ℕ → K)
    (i : Fin n) : K := pairing (liftRows x) (atRow m i.val)

def checkPivot (n j : ℕ) (s : ℤ) (m w : MatrixRows) (a b : Row) :=
  (List.range n).all (fun i => dot (atRow m i) a + dot (atRow w i) b ==
    if i == j then s else 0)

def pivot {K : Type*} [CommRing K] (j : ℕ) (s : ℤ) {d : ℕ} (i : Fin d) : K :=
  if i.val == j then (s : K) else 0

variable {K : Type*} [CommRing K] {n j d : ℕ} {s : ℤ} {m w : MatrixRows} {a b : Row}

theorem pivot_eq (h : checkPivot n j s m w a b = true) (hd : d ≤ n)
    (i : Fin d) :
    evaluate d m (ket K a) i + evaluate d w (ket K b) i = pivot j s i := by
  have hi := lt_of_lt_of_le i.isLt hd
  have he := eq_of_beq (List.all_eq_true.mp h i.val (List.mem_range.mpr hi))
  rw [evaluate,evaluate,← dot_eq,← dot_eq,← Int.cast_add,he,pivot]
  split <;> simp

theorem silent (h : checkPivot n n 0 m w a b = true) :
    evaluate n m (ket K a) + evaluate n w (ket K b) = 0 := by
  funext i
  rw [Pi.add_apply,pivot_eq h le_rfl]
  simp [pivot]

theorem empty_evaluate (n : ℕ) :
    evaluate n [] (ket K []) = 0 := by
  funext i
  simp [evaluate,atRow,pairing]

theorem solo_silent (h : checkPivot n n 0 m [] a [] = true) :
    evaluate n m (ket K a) = 0 := by
  simpa only [empty_evaluate,add_zero] using (silent (K:=K) h)

theorem solo_pivot (h : checkPivot n j s m [] a [] = true) (hd : d ≤ n) (i : Fin d) :
    evaluate d m (ket K a) i = pivot j s i := by
  have he := pivot_eq (K:=K) h hd i
  rw [empty_evaluate,Pi.zero_apply,add_zero] at he
  exact he

end FQHEResearch.ChargedB09
