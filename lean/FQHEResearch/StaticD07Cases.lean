import FQHEResearch.StaticD07Rational

/-! Parameters for the two partitions in (D.16)–(D.19). -/

namespace FQHEResearch.StaticD07

inductive Split
  | four
  | five
  deriving DecidableEq

namespace Split

def size : Split → ℕ
  | four => 4
  | five => 5

def groups : Split → ℕ
  | four => 3
  | five => 10

def degree : Split → ℕ → ℕ
  | four, p => 2*(p-2)
  | five, p => 4*(p-1)

def rho : Split → ℚ
  | four => 0
  | five => 2/3

def crossing : Split → ℚ
  | four => 1/2
  | five => 7/12

def allowed : Split → ℕ → Prop
  | four, p => 3 ≤ p
  | five, p => 1 ≤ p

instance (t : Split) (p : ℕ) : Decidable (t.allowed p) := by
  cases t <;> unfold allowed <;> infer_instance

variable (t : Split)

def D (p : ℕ) := t.degree p + t.size
def pairs := t.size.choose 2
def count := 2^t.size - t.size - 1
def floor (p : ℕ) := t.pairs * (p+1) + 2

theorem rho_mem : 0 ≤ (t.rho:ℝ) ∧ (t.rho:ℝ) < 1 := by cases t <;> norm_num [rho]

theorem crossing_mem : 0 ≤ (t.crossing:ℝ) ∧ (t.crossing:ℝ) < 1 := by
  cases t <;> norm_num [crossing]

def check (p : ℕ) (ω B δ : ℚ) (M : ℕ) : Prop :=
  t.allowed p ∧ t.degree p ≤ M ∧ t.floor p ≤ M ∧
    checkQ t.rho t.crossing (t.count * (t.pairs * ω)) B δ
      (t.D p) (p+2) t.groups (M-t.degree p)

instance (p : ℕ) (ω B δ : ℚ) (M : ℕ) : Decidable (t.check p ω B δ M) := by
  unfold check
  infer_instance

structure Threshold (p : ℕ) (ω B δ : ℝ) (M : ℕ) : Prop where
  valid : t.allowed p
  degree_le : t.degree p ≤ M
  floor_le : t.floor p ≤ M
  gate : Gate t.rho t.crossing (t.count * (t.pairs * ω)) B δ
    (t.D p) (p+2) t.groups (M-t.degree p)

theorem check_iff (p : ℕ) (ω B δ : ℚ) (M : ℕ) :
    t.check p ω B δ M ↔ t.Threshold p ω B δ M := by
  rw [check, checkQ_iff]
  push_cast
  exact ⟨fun ⟨h₁,h₂,h₃,h₄⟩ => ⟨h₁,h₂,h₃,h₄⟩, fun h =>
    ⟨h.valid,h.degree_le,h.floor_le,h.gate⟩⟩

end Split
end FQHEResearch.StaticD07
