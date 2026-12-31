import FQHEResearch.StaticD06Ket

/-! The matching bands are exactly orthogonal. Each application of the
first annihilator uses up a transverse quantum in the other chart. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane MvPolynomial
noncomputable section

def transfer (t u l : I) : ℂ :=
  (StaticD03.TK.isum fun i => axisAt t 0 i * axisAt u l i : ℤ)

theorem lower_ket {t u : I} (h : t ≠ u) (m a b : ℕ) :
    lower (axisAt t 0) (ket u m a b) =
      C (a * transfer t u 1) * ket u m (a-1) b +
      C (b * transfer t u 2) * ket u m a (b-1) := by
  simp only [ket,lower_mul,lower_power,coord,lower_cross h,lower_one]
  simp only [lower_create,transfer,map_mul]
  ring

theorem different_frames {t u : I} (h : t ≠ u) (n d m a b : ℕ)
    (f : P 4) (hn : a+b < n) :
    pairing (d+n) (coord t 0 ^ n * f) (ket u m a b) = 0 := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc,coord,pairing_create,lower_ket h,
      pairing_add,pairing_mul,pairing_mul]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0:ℂ))
    · by_cases ha : a = 0
      · simp [ha]
      · exact mul_eq_zero_of_right _ (ih (a-1) b (by omega))
    · by_cases hb : b = 0
      · simp [hb]
      · exact mul_eq_zero_of_right _ (ih a (b-1) (by omega))

def count (M : ℕ) (s : Slot) := M - (s.2.1 + s.2.2)
def raw (M : ℕ) (s : Slot) := ket s.1 (count M s) s.2.1 s.2.2
def rawWeight (M : ℕ) (s : Slot) := ketWeight (count M s) s.2.1 s.2.2

theorem raw_relative {p M : ℕ} (hm : cutoff p ≤ M) {s : Slot} (hs : s ∈ slots p) :
    StaticD05.Relative 4 M (raw M s) := by
  rcases s with ⟨t,j,k⟩
  have h := mem_slots.mp hs
  have he : k+j+count M (t,j,k) = M := by unfold count; dsimp; omega
  have ht := ket_relative t (count M (t,j,k)) j k
  rw [he] at ht
  exact ht

theorem raw_gram {p M : ℕ} (hm : 2 * cutoff p < M) {s r : Slot}
    (hs : s ∈ slots p) (hr : r ∈ slots p) :
    pairing M (raw M s) (raw M r) = if s = r then (rawWeight M s : ℂ) else 0 := by
  rcases s with ⟨t,j,k⟩
  rcases r with ⟨u,a,b⟩
  have h := mem_slots.mp hs
  have h' := mem_slots.mp hr
  have he : k+j+count M (t,j,k) = M := by unfold count; dsimp; omega
  conv => lhs; arg 1; rw [← he]
  by_cases ht : t = u
  · subst u
    rw [raw,raw,pairing_ket]
    simp only [Prod.mk.injEq,true_and,rawWeight]
    split_ifs <;> first | rfl | (unfold count at *; dsimp at *; omega)
  · rw [if_neg (by simp [ht])]
    exact different_frames ht _ _ _ _ _ _ (by unfold count; dsimp; omega)

end
end FQHEResearch.StaticD06
