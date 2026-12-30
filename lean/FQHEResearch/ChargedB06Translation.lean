import FQHEResearch.ChargedB06Table
import FQHEResearch.ChargedB06Echelon

/-! Paper II, B.29 in occupation coordinates. A derivative row has one
entry for every distinct power x < f, of weight (x+1) times its number
of occurrences. Raising that power changes the label by 15·16^x. -/

namespace FQHEResearch.ChargedB06

def count (b x : ℕ) := (b >>> (4*x)) % 16

def term (b x : ℕ) := b + 15 * orb x

def translation (c : ℕ → ℂ) (b f : ℕ) : ℂ :=
  ∑ x ∈ Finset.range f, ((count b x * (x+1) : ℕ) : ℂ) * c (term b x)

def highest (N f D : ℕ) : Submodule ℂ (ℕ → ℂ) where
  carrier := {c | (∀ k ∉ labels N f D 0, c k = 0) ∧
    ∀ b ∈ labels N f (D-1) 1, translation c b f = 0}
  zero_mem' := by simp [translation]
  add_mem' := by
    intro c c' h h'
    refine ⟨fun k hk => by simp [h.1 k hk, h'.1 k hk], fun b hb => ?_⟩
    simp only [translation, Pi.add_apply, mul_add (_:ℂ), Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (h.2 b hb) (h'.2 b hb)).trans (add_zero _)
  smul_mem' := by
    intro a c h
    refine ⟨fun k hk => by simp [h.1 k hk], fun b hb => ?_⟩
    simp only [translation, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum]
    exact (congrArg (a * ·) (h.2 b hb)).trans (mul_zero _)

def collect (t : Table) (b : ℕ) : ℕ → Row
  | 0 => []
  | x+1 =>
    let r := collect t b x
    if count b x == 0 then r else
    let j := t.pos (term b x)
    if j < t.size then (j, count b x * (x+1)) :: r else r

def read (t : Table) (v : ℕ → ℂ) (k : ℕ) : ℂ :=
  if t.pos k < t.size then v (t.pos k) else 0

theorem translation_read (t : Table) (v : ℕ → ℂ) (b f : ℕ) :
    translation (read t v) b f = eval v (collect t b f) := by
  unfold translation
  induction f with
  | zero => simp [collect, eval]
  | succ x ih =>
    rw [Finset.sum_range_succ, ih, add_comm, collect]
    dsimp only
    by_cases hx : count b x = 0
    · simp [hx]
    by_cases hj : t.pos (term b x) < t.size <;> simp [read, hx, hj, eval]

theorem Table.Exact.outside {t : Table} {s : Set ℕ} (ht : t.Exact s)
    (v : ℕ → ℂ) {k : ℕ} (hk : k ∉ s) : read t v k = 0 := by
  unfold read
  split
  next hi =>
    exfalso
    apply hk
    have he : t.key (t.pos k) = k := by
      unfold Table.pos at hi ⊢
      by_cases he : t.key (t.addr k) = k
      · simp [he]
      · simp [he] at hi
    exact he ▸ ht.mem _ hi
  next => rfl

theorem Table.Exact.restore {t : Table} {s : Set ℕ} (ht : t.Exact s)
    {c : ℕ → ℂ} (hz : ∀ k ∉ s, c k = 0) : read t (fun i => c (t.key i)) = c := by
  funext k
  by_cases hk : k ∈ s
  · simp [read, (ht.right k hk).1, (ht.right k hk).2]
  · rw [ht.outside _ hk, hz _ hk]

end FQHEResearch.ChargedB06
