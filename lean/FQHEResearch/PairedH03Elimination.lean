import FQHEResearch.PairedH03Balance

/-! Low-order elimination of all mixed and noncritical double markings. -/
namespace FQHEResearch.PairedH03

structure Shape where
  A : ℕ
  l : ℕ
  b : ℕ
  v : ℕ
  deriving DecidableEq

namespace Shape

def size (q : Shape) := 2*q.A + 3*q.l + 4*q.b + q.v
def pairs (q : Shape) := q.A + q.l + q.b
def singles (q : Shape) := q.l + 2*q.b + q.v
def shift (χ : ℕ) (q : Shape) := offset χ q.A q.l q.b q.v

theorem size_eq (q : Shape) : q.size = 2*q.pairs + q.singles := by
  unfold size pairs singles
  omega

variable {q : Shape} {m R χ : ℕ}

theorem remaining (hm : Large m R) (hs : q.size = m) (hc : q.shift χ ≤ R) :
    q.b = 0 ∧ R ≤ q.A ∨ χ = 0 ∧ q.A = 0 ∧ R < q.b := by
  unfold shift offset at hc
  have hl := marked_small (R := R) (l := q.l) (v := q.v) (by omega)
  unfold size at hs
  unfold Large at hm
  by_cases hb : q.b = 0
  · left; omega
  have ha : q.A = 0 := by
    by_contra hn
    have : q.A+q.b ≤ R+1 := by
      have h : q.b*q.A ≤ R := by omega
      nlinarith [show 1 ≤ q.A by omega, show 1 ≤ q.b by omega]
    omega
  have hbig : R < q.b := by omega
  refine Or.inr ⟨?_,ha,hbig⟩
  by_contra hχ
  have hc' : q.b*(q.b-1+q.l) ≤ R := by
    apply le_trans _ (show χ*q.b*(q.b-1+q.l) ≤ R by omega)
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hb' : 2*q.b ≤ cutoff R := by
    unfold cutoff
    have hh : 2*q.b-1 ≤ Nat.sqrt (1+4*R) := by
      apply Nat.le_sqrt.mpr
      have hle : q.b*(q.b-1) ≤ R :=
        (Nat.mul_le_mul_left q.b (Nat.le_add_right _ q.l)).trans hc'
      have he : q.b*(q.b-1) + q.b = q.b*q.b := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q.b)]
      have h₃ : 2*q.b-1+1 = 2*q.b := by omega
      nlinarith [congrArg (fun x : ℕ => x*x) h₃]
    omega
  omega

theorem separated {r : Shape} (hm : Large m R)
    (hr : r.size = m) (hs : q.size = m) (hc : q.shift χ ≤ R) (hd : r.shift χ ≤ R)
    (h₀ : r.b = 0) (h₁ : q.A = 0) : q.pairs < r.pairs := by
  unfold shift offset at hc hd
  have hl := marked_small (R := R) (l := q.l) (v := q.v) (by omega)
  have hk := marked_small (R := R) (l := r.l) (v := r.v) (by omega)
  unfold size at hr hs
  unfold Large at hm
  unfold pairs
  omega

end Shape
end FQHEResearch.PairedH03
