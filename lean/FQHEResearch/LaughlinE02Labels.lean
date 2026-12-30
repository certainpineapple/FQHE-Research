import FQHEResearch.LaughlinE02Mixed

/-! The centered boson occupations and their ordinary generating monomials. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin.Boson

abbrev Label (a A : ℕ) (d : ℤ) := Rect a (width 2 a A) d
abbrev Y := MvPolynomial ℕ ℂ
abbrev XY := MvPolynomial ℕ Y

variable {a A : ℕ} {d : ℤ}

theorem width_two (a A : ℕ) : width 2 a A = (A : ℤ) - a := by
  simp [width]

theorem fits (q : Label a A d) : a ≤ A := by
  have h := q.property.1
  rw [width_two] at h
  omega

def center (q : Label a A d) := shifted 1 q.val

theorem center_lt (q : Label a A d) (i : Fin a) : center q i < A := by
  have h := (q.property.2.2.1 i).trans (width_two a A).le
  have := i.isLt
  simp only [center, shifted, one_mul]
  omega

theorem center_size (q : Label a A d) : size (center q) = root 2 a + (d : ℤ) := by
  rw [center, shifted_size, show size q.val = d from q.property.2.2.2, add_comm]

theorem center_mono (q : Label a A d) : Monotone (center q) :=
  fun _ _ h => Nat.add_le_add_right (q.property.2.1 h) _

def mark (x : Exp a) : ℕ →₀ ℕ := ∑ i, Finsupp.single (x i) 1

def tag (q : Label a A d) := mark (center q)

theorem mark_sum {T : Type} [AddCommMonoid T] (x : Exp a) (f : ℕ → T) :
    Finsupp.weight f (mark x) = ∑ i, f (x i) := by
  simp [mark, map_sum, Finsupp.weight_single]

theorem mark_degree (x : Exp a) : (mark x).degree = a := by
  rw [Finsupp.degree_eq_weight_one, mark_sum]
  simp

theorem mark_size {x y : Exp a} (h : mark x = mark y) : size x = size y := by
  simpa only [mark_sum, size] using congrArg (Finsupp.weight (fun j : ℕ => (j : ℤ))) h

theorem mark_le (x : Exp a) (k : ℕ) :
    Fintype.card {i // x i ≤ k} =
      Finsupp.weight (fun j : ℕ => if j ≤ k then (1 : ℕ) else 0) (mark x) := by
  rw [mark_sum, Fintype.card_subtype, Finset.card_filter]

theorem tag_injective : Function.Injective (tag (a := a) (A := A) (d := d)) := by
  intro p q h
  have he (i : Fin a) (n : ℕ) : center p i ≤ n ↔ center q i ≤ n := by
    rw [← Tuple.lt_card_le_iff_apply_le_of_monotone _ _ (center_mono p),
      ← Tuple.lt_card_le_iff_apply_le_of_monotone _ _ (center_mono q),
      mark_le, mark_le, show mark (center p) = mark (center q) from h]
  apply Subtype.ext
  funext i
  have hc := le_antisymm ((he i _).mpr le_rfl) ((he i _).mp le_rfl)
  exact Nat.add_right_cancel hc

theorem mark_mono {R : Type} [CommSemiring R] (x : Exp a) :
    (∏ i, (X (x i) : MvPolynomial ℕ R)) = monomial (mark x) 1 :=
  (monomial_sum_one Finset.univ (fun i => Finsupp.single (x i) 1)).symm

end FQHEResearch.Laughlin.Boson
