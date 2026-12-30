import FQHEResearch.LaughlinE05Mixed

namespace FQHEResearch.LaughlinE05
open Finset
noncomputable section

variable {L a j p flux : ℕ} {h : ∀ n, Block n L} {ι : Type}

/-- A positive form with the zero-energy criterion built in. -/
def Penalty (B : Block a L) : Prop :=
  ∀ x, (B x x).im = 0 ∧ 0 ≤ (B x x).re ∧ ((B x x).re = 0 → Kills B x)

theorem Penalty.positive {B : Block a L} (hb : Penalty B) : Positive B := by
  intro x
  exact ⟨_,(hb x).2.1,Complex.ext rfl (hb x).1⟩

def combine (s : Finset ι) (F : ι → Block a L) (c : ℝ) : Block a L :=
  fun y x => (c : ℂ) * ∑ i ∈ s, F i y x

theorem combine_zero {s : Finset ι} {F : ι → Block a L} {c : ℝ}
    (hc : 0 < c) (hf : ∀ i ∈ s, Penalty (F i)) (x : Ket a L)
    (hz : (combine s F c x x).re = 0) : ∀ i ∈ s, Kills (F i) x := by
  simp only [combine,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.re_sum] at hz
  have he := (mul_eq_zero.mp hz).resolve_left hc.ne'
  intro i hi
  exact (hf i hi x).2.2 ((sum_eq_zero_iff_of_nonneg
    (fun k hk => (hf k hk x).2.1)).mp he i hi)

theorem combine_kills {s : Finset ι} {F : ι → Block a L} {c : ℝ}
    (hc : 0 < c) (hf : ∀ i ∈ s, Penalty (F i)) (x : Ket a L) :
    Kills (combine s F c) x ↔ ∀ i ∈ s, Kills (F i) x := by
  constructor
  · exact fun h => combine_zero hc hf x (by rw [h]; rfl)
  · intro h y
    rw [combine,sum_eq_zero (fun i hi => h i hi y),mul_zero]

theorem combine_penalty {s : Finset ι} {F : ι → Block a L} {c : ℝ}
    (hc : 0 < c) (hf : ∀ i ∈ s, Penalty (F i)) : Penalty (combine s F c) := by
  intro x
  refine ⟨?_,?_,fun hz => (combine_kills hc hf x).mpr (combine_zero hc hf x hz)⟩
  · simp only [combine,Complex.mul_im,Complex.ofReal_im,Complex.im_sum,
      sum_eq_zero (fun i hi => (hf i hi x).1),mul_zero,zero_mul,add_zero]
  · simp only [combine,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.re_sum]
    exact mul_nonneg hc.le (sum_nonneg fun i hi => (hf i hi x).2.1)

theorem pull_penalty {B : Block a L} (hb : Penalty B) (i : Fin (L+1)) :
    Penalty (fun x y => B (remove flux i x) (remove flux i y)) := by
  intro x
  have h := hb (remove flux i x)
  exact ⟨h.1,h.2.1,fun hz y => h.2.2 hz _⟩

theorem lift_combine (hj : j < a+1) (h : ∀ n, Block n L) (flux : ℕ) :
    liftTerm flux j h (a+1) =
      combine univ (fun i y x => liftTerm flux j h a (remove flux i y) (remove flux i x))
        (((a+1-j:ℕ):ℝ)⁻¹) := by
  funext y x
  simp only [liftTerm,if_neg hj.ne,if_pos hj,combine,Complex.ofReal_inv,Complex.ofReal_natCast]

theorem lift_penalty (hh : Penalty (h j)) (a flux : ℕ) :
    Penalty (liftTerm flux j h a) := by
  induction a with
  | zero =>
    by_cases he : j = 0
    · subst j; rw [lift_self]; exact hh
    · rw [lift_above h (by omega : 0 < j)]
      exact fun _ => ⟨rfl,le_rfl,fun _ _ => rfl⟩
  | succ a ih =>
    rcases lt_trichotomy j (a+1) with hl | he | hg
    · rw [lift_combine hl]
      apply combine_penalty (inv_pos.mpr (by exact_mod_cast Nat.sub_pos_of_lt hl))
      exact fun i _ => pull_penalty ih i
    · subst j; rw [lift_self]; exact hh
    · rw [lift_above h hg]; exact fun _ => ⟨rfl,le_rfl,fun _ _ => rfl⟩

end
end FQHEResearch.LaughlinE05
