import FQHEResearch.StaticD06Pair

/-! Normal ordering in the relative and center oscillators of (D.22).
The polynomial has no holomorphic center variable. Coefficient indices
are the powers of ζ, ζ̄ and Z̄, in this order. -/

namespace FQHEResearch.StaticD06
noncomputable section

abbrev Series := ℕ → ℕ → ℕ → ℝ

def mon (r s t : ℕ) : Series := fun a b c =>
  if a = r ∧ b = s ∧ c = t then 1 else 0

def relativeRaise (F : Series) : Series := fun a b c =>
  (if b = 0 then 0 else F a (b-1) c) - (a+1:ℝ) * F (a+1) b c

def centerRaise (F : Series) : Series := fun a b c =>
  if c = 0 then 0 else F a b (c-1)

theorem raise_mon (r s t a b c : ℕ) :
    relativeRaise (mon (r+1) s t) a b c =
      mon (r+1) (s+1) t a b c - (r+1:ℝ) * mon r s t a b c := by
  unfold relativeRaise mon
  split_ifs <;> first | omega | (subst_vars; simp_all)

theorem raise_twice (j a b c : ℕ) :
    relativeRaise (relativeRaise (mon (j+2) 0 0)) a b c =
      mon (j+2) 2 0 a b c - 2*(j+2:ℝ)*mon (j+1) 1 0 a b c +
      (j+1:ℝ)*(j+2)*mon j 0 0 a b c := by
  have h : relativeRaise (relativeRaise (mon (j+2) 0 0)) a b c =
      relativeRaise (mon (j+2) 1 0) a b c -
      ((↑(j+1) : ℝ)+1)*relativeRaise (mon (j+1) 0 0) a b c := by
    unfold relativeRaise
    change (if b = 0 then 0 else relativeRaise (mon (j+2) 0 0) a (b-1) c) -
      (a+1:ℝ) * relativeRaise (mon (j+2) 0 0) (a+1) b c = _
    simp only [raise_mon]
    split <;> ring
  rw [h, raise_mon, raise_mon]
  push_cast
  ring

theorem center_twice (j a b c : ℕ) :
    centerRaise (centerRaise (mon j 0 0)) a b c = mon j 0 2 a b c := by
  unfold centerRaise mon
  split_ifs <;> first | rfl | omega

/-- The unnormalized oscillators, before dividing by √(j!). -/
def wave (j : ℕ) (x : Amplitude) : Series := fun a b c =>
  x 0 * mon j 0 0 a b c + x 1 * relativeRaise (mon (j+1) 0 0) a b c +
  x 2 * (relativeRaise (relativeRaise (mon (j+2) 0 0)) a b c -
    centerRaise (centerRaise (mon (j+2) 0 0)) a b c)

def lead (j : ℕ) (x : Amplitude) := x 0 - (j+1:ℝ)*x 1 + (j+1:ℝ)*(j+2)*x 2
def nextJet (j : ℕ) (x : Amplitude) := x 1 - 2*(j+2:ℝ)*x 2

theorem wave_coeff (j : ℕ) (x : Amplitude) (a b c : ℕ) :
    wave j x a b c =
      lead j x * mon j 0 0 a b c + nextJet j x * mon (j+1) 1 0 a b c -
      x 2 * mon (j+2) 0 2 a b c + x 2 * mon (j+2) 2 0 a b c := by
  rw [wave, raise_mon, raise_twice, center_twice, lead, nextJet]
  ring

end
end FQHEResearch.StaticD06
