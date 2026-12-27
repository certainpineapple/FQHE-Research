import FQHEResearch.LaughlinE04Power
import FQHEResearch.LaughlinE04Window

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open PowerSeries
variable {R : Type} [CommRing R] [Algebra ℝ R] {a b : ℕ}

def elementary (x : Fin a → R) : PowerSeries R := ∏ i, forward (x i)

lemma flow_elementary (x : Fin a → R) (m : ℕ) :
    Flow (elementary x ^ m) (fun k => (-(m : ℝ)) • powers x k) := by
  have h := (flow_prod univ (fun i => forward (x i))
    (fun i (k : ℕ) => - x i ^ (k+1)) (fun i _ => flow_forward _)).pow m
  simpa [elementary, powers, Algebra.smul_def] using h

lemma flow_complete (x : Fin a → R) (r : ℕ) :
    Flow (complete x r) (fun k => (r : ℝ) • powers x k) := by
  have h := (flow_prod univ (fun i => back (x i))
    (fun i (k : ℕ) => x i ^ (k+1)) (fun i _ => flow_back _)).pow r
  simpa [complete, powers, Algebra.smul_def, prod_pow] using h

theorem complete_expansion (x : Fin a → R) (r d : ℕ) :
    coeff R d (complete x r) = moment r d (pw x) := (flow_complete x r).expansion _

theorem elementary_expansion (x : Fin a → R) (m d : ℕ) :
    coeff R d (elementary x ^ m) = moment (-(m : ℝ)) d (pw x) :=
  (flow_elementary x m).expansion _

theorem kernel_expansion (x : Fin a → R) (y : Fin b → R) (c : ℝ)
    (F : (Fin a → R) → PowerSeries R)
    (h : ∀ z, Flow (F z) (fun k => c • powers z k)) (d : ℕ) :
    coeff R d (∏ j, F (fun i => x i * y j)) =
      moment c d (fun w => pw x w * pw y w) := by
  let A := fun k => powers x k * powers y k
  have hp : Flow (∏ j, F (fun i => x i * y j)) (fun k => c • A k) := by
    have hf := flow_prod univ (fun j => F (fun i => x i * y j))
      (fun j k => c • powers (fun i => x i * y j) k) (fun _ _ => h _)
    convert hf using 1
    funext k
    simp only [A, powers, mul_pow, ← smul_sum, ← sum_mul, mul_sum]
  rw [hp.expansion]
  exact moment_congr c d fun w _ => word_mul (powers x) (powers y) w

omit [Algebra ℝ R] in
lemma pw_scale (x : Fin a → R) (t : R) (w : List ℕ) :
    pw (fun i => x i * t) w = t ^ wt w * pw x w := by
  unfold pw
  induction w with
  | nil => simp [wt, word]
  | cons k w ih =>
    rw [word_cons, word_cons, ih, wt, pow_add]
    simp only [powers, mul_pow, ← sum_mul]
    ring

lemma complete_scale (x : Fin a → R) (t : R) (r d : ℕ) :
    coeff R d (complete (fun i => x i * t) r) = t ^ d * coeff R d (complete x r) := by
  rw [complete_expansion, complete_expansion]
  have h := map_moment (LinearMap.mul ℝ R (t ^ d)) r d (pw x)
  refine Eq.trans ?_ h.symm
  exact moment_congr _ _ fun w hw => by rw [pw_scale, hw]; rfl

end FQHEResearch.LaughlinE04
