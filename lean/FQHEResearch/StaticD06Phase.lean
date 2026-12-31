import FQHEResearch.StaticD06Frame

/-! Statistics signs in an arbitrary oriented matching chart. -/

namespace FQHEResearch.StaticD06
noncomputable section

def phase (n : ℕ) := (-1:ℂ)^n

theorem phase_mod (n : ℕ) : phase n = sign (n%2) := by
  have h : phase n = (-1:ℂ)^(n%2) := by
    conv => lhs; unfold phase; rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
    simp
  rw [h]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with ht|ht <;> simp [ht,sign]

theorem phase_eq {a b : ℕ} : phase a = phase b ↔ a % 2 = b % 2 := by
  rw [phase_mod,phase_mod]
  unfold sign
  split_ifs <;> norm_num <;> omega

theorem phase_add (a b : ℕ) : phase (a+b) = phase a * phase b := pow_add _ _ _

def crossing (p : ℕ) (f : Frame) : ℂ := phase ((p-1) * inversions (labels f))

def turn (b : Bool) (n : ℕ) : ℂ := if b then phase n else 1

theorem turn_flag (b : Bool) (n : ℕ) : phase (n * flag b) = turn b n := by
  cases b <;> simp [turn,flag,phase]

theorem turn_sq (b : Bool) (n : ℕ) : turn b n * turn b n = 1 := by
  cases b <;> simp [turn,phase_mod,sign_sq]

theorem crossing_eq (p : ℕ) (f : Frame) :
    crossing p f = χ p f.1 * turn f.2.2.1 (p-1) * turn f.2.2.2 (p-1) := by
  have h : crossing p f =
      phase ((p-1) * (flag (f.1 = 1) + flag f.2.2.1 + flag f.2.2.2)) := by
    apply phase_eq.mpr
    rw [Nat.mul_mod,frame_parity,← Nat.mul_mod]
  rw [h,mul_add,mul_add,phase_add,phase_add,turn_flag,turn_flag,turn_flag]
  simp [χ,turn,phase]

/-- Flipping the inter-pair direction acts on its M−j−k quanta. -/
def oriented (M : ℕ) (x : Band) (f : Frame) (j k : ℕ) : ℂ :=
  turn f.2.1 (M-(j+k)) * turn f.2.2.1 j * turn f.2.2.2 k *
    (if f.2.1 then x (f.1,k,j) else x (f.1,j,k))

def Covariant (p M : ℕ) (x : Band) : Prop :=
  (∀ t j k, x (t,j,k) ≠ 0 → j+k ≤ cutoff p) ∧
  ∀ f j k, oriented M x f j k = crossing p f * x (0,j,k)

theorem permute_of_covariant {p M : ℕ} {x : Band} (h : Covariant p M x)
    (t : I) (j k : ℕ) : x (t,j,k) = χ p t * x (0,j,k) := by
  simpa [oriented,crossing_eq,base,turn] using h.2 (base t) j k

end
end FQHEResearch.StaticD06
