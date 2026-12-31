import FQHEResearch.ChargedB09Witness

/-! Evaluate a projected coefficient on a sparse integer state.
The two filters are optional caches. They never discard a nonzero
contribution to the delta pairing. -/

namespace FQHEResearch.ChargedB09

def select (v : List Term) (d i : ℕ) := v.filter (fun t => t.1 % d == i)

theorem select_eq {K : Type*} [CommRing K] (v : List Term) (d r : ℕ) :
    ket K (select v d (r % d)) r = ket K v r := by
  induction v with
  | nil => rfl
  | cons t ts ih =>
    change ket K (List.filter _ (t :: ts)) r = _
    rw [List.filter_cons]
    split
    · rw [ket_cons,ket_cons]
      exact congrArg (_ + ·) ih
    · next h =>
      have hn : r ≠ t.1 := by rintro rfl; simp at h
      rw [ket_cons]
      simp only [delta, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, if_false,
        mul_zero, zero_add]
      exact ih

def fast (v : List Term) (r : ℕ) : ℤ :=
  let rows := lookup (select v 16)
  let b := lookup (fun j => select (rows (j % 16)) 256 j)
  ket ℤ (b (r % 256)) r

theorem lookup_eq {α : Type} (f : ℕ → α) (r : ℕ) : lookup f r = f r := by
  cases r <;> rfl

theorem fast_eq (v : List Term) (r : ℕ) : fast v r = ket ℤ v r := by
  simp only [fast, lookup_eq, select_eq, Nat.mod_mod_of_dvd _ (show 16 ∣ 256 by decide)]

variable {K : Type*} [CommRing K]

theorem pairing_int (x : ℕ → ℤ) (u : List Term) :
    (pairing (K := ℤ) x u : K) = pairing (fun i => (x i : K)) u := by
  induction u with
  | nil => simp [pairing]
  | cons a as ih => simp [pairing, ih]

theorem fast_cast (v : List Term) (r : ℕ) : (fast v r : K) = ket K v r := by
  rw [fast_eq, ket, pairing_int, ket]
  congr 1
  funext i
  simp [delta, apply_ite Int.cast]

def dot (u v : List Term) := pairing (liftRows (fast v)) u

theorem dot_eq (u v : List Term) :
    (dot u v : K) = pairing (liftRows (ket K v)) u := by
  rw [dot, pairing_int]
  simp only [liftRows, fast_cast]
  rfl

end FQHEResearch.ChargedB09
