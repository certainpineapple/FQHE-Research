import FQHEResearch.StaticD03Growth
import FQHEResearch.StaticD03FiniteJet

/-! Bounds for unbounded guiding exponents in the opposite chart.
All Taylor orders are fixed before taking the flux limit. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter
noncomputable section

def Controlled (a : ℕ → ℕ) := Tame (fun n => (a n : ℝ))

namespace Controlled

variable {a b : ℕ → ℕ}

theorem below (hb : Controlled b) (ha : ∀ n, a n ≤ b n) : Controlled a := by
  apply Tame.of_le hb
  exact Eventually.of_forall fun n => by simpa using ha n

theorem const (r : ℕ) : Controlled (fun _ => r) := Tame.const _

theorem shift (r : ℕ) : Controlled (fun n => n+r) := by
  simpa only [Controlled, Nat.cast_add] using Tame.nat.add (Tame.const (r:ℝ))

theorem max (ha : Controlled a) (hb : Controlled b) : Controlled (fun n => Max.max (a n) (b n)) := by
  have hc : Controlled (fun n => a n + b n) := by
    simpa only [Controlled, Nat.cast_add] using Tame.add ha hb
  exact hc.below fun _ => by omega

theorem choose (ha : Controlled a) (k : ℕ) :
    Tame (fun n => ((a n).choose k : ℝ)) := by
  refine (Tame.pow ha k).of_le (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.choose_le_pow _ _

theorem signs (ha : Controlled a) (hb : Controlled b) (k : ℕ) :
    Tame (fun n => Chart.signs (a n) (b n) k) := by
  unfold Chart.signs
  exact Tame.sum _ _ fun i => ((Tame.const _).mul (ha.choose i)).mul (hb.choose (k-i))

theorem common (ha : Controlled a) (j : ℕ) :
    Tame (fun n => Chart.common (a n) j (1/n)) := by
  have h : Tame (fun n => falling 1 1 (a n) j (1/n)) := by
    unfold falling
    exact Tame.prod _ _ fun i => (Tame.const _).add
      ((((Tame.const _).sub ha).sub (Tame.const (i:ℝ))).mul Tame.inv)
  unfold Chart.common
  simp only [div_eq_mul_inv]
  exact ((Tame.inv.neg.pow j).mul h).mul (Tame.const _)

theorem carrier (ha : Controlled a) (hb : Controlled b) (r : ℕ) :
    Tame (fun n => Chart.carrier (a n) (b n) r (1/n)) := by
  have hm := ha.max hb
  unfold Chart.carrier
  refine Tame.sum _ _ fun j => (hm.common j).mul ((Tame.inv.pow _).mul ?_)
  exact signs (hm.below fun _ => Nat.sub_le _ _) (hm.below fun _ => Nat.sub_le _ _) _

end Controlled

theorem jet_tame (u : ℕ → Product)
    (ha : Controlled fun n => (u n).left.z) (hb : Controlled fun n => (u n).right.z)
    (hc : Controlled fun n => (u n).left.bar) (hd : Controlled fun n => (u n).right.bar)
    (k h r s : ℕ) :
    Tame (fun n => jet (u n) k h r s (1/n)) :=
  (((ha.carrier hb r).mul (ha.signs hb (k-r))).mul
    ((Tame.inv.pow s).mul (Controlled.signs
      ((Controlled.const 1).below fun _ => Nat.sub_le _ _)
      ((Controlled.const 1).below fun _ => Nat.sub_le _ _) s))).mul (hc.signs hd (h-s))

end
end FQHEResearch.StaticD03.Sphere