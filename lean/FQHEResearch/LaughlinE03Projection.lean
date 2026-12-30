import FQHEResearch.LaughlinE03Expansion
import FQHEResearch.LaughlinE03RowSpace
import FQHEResearch.LaughlinE03Recover

/-! Each coefficient of the determinant belongs to a simultaneous
linear image of the row spaces of the matched cut. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open FQHEResearch.Laughlin PowerSeries

theorem project_term {R : Type*} [CommRing R] [Algebra ℂ R]
    (ε : ℤ) (c : ℂ) (L : PowerSeries ℂ) (H : R) (k : ℕ) :
    coeff R k (-((ε : ℤ) : PowerSeries R) * (C R (algebraMap ℂ R c) *
      (PowerSeries.map (algebraMap ℂ R) L * C R H))) =
      (-((ε : ℤ) : ℂ) * coeff ℂ k L * c) • H := by
  rw [neg_mul, map_neg, ← map_intCast (C R), coeff_C_mul, coeff_C_mul, coeff_mul_C,
    coeff_map, Algebra.smul_def, map_mul, map_mul, map_neg, map_intCast]
  ring

variable {s a b m : ℕ} {D : Finset ℤ}

def sample (s b m : ℕ) (D : Finset ℤ) (d : D) (y : Orb 3 b (s+b) d.val) : Q s m :=
  hi s m (Laughlin.flip (3*s) y.val)

theorem grid_in_rows (hs : s+1 = a+b) (hm : m+b = 2*s) (ha : a ≤ b) (hD : Covers s a D)
    (k : ℕ) : coeff _ k (grid s a m).det ∈ LinearMap.range
      (readRows (fun d : D => block (layout hs) 3 (s+a) (s+b) d.val) (sample s b m D)) := by
  let A := fun d : D => block (layout hs) 3 (s+a) (s+b) d.val
  let c := fun (d : D) (x : Orb 3 a (s+a) d.val) =>
    -((basisSign s : ℤ) : ℂ) * coeff ℂ k (lo s m x.val)
  let φ := (C (Q s m)).comp (algebraMap ℂ (Q s m))
  have he : coeff _ k (grid s a m).det =
      ∑ d : D, ∑ x, ∑ y, (c d x * A d x y) • sample s b m D d y := by
    rw [realization hs hm ha, window_sum hs hm hD φ, Finset.mul_sum, map_sum,
      Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro d _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [place, weight_join hs, φ, RingHom.comp_apply, project_term]
    rfl
  rw [he]
  exact readRows_mem A (sample s b m D) c

theorem matched_total_lower (hs : s+1 = a+b) (hn : 2 ≤ a+b) (ha : a ≤ b)
    (hD : Covers s a D) :
    (a+b).choose a ≤ ∑ d : D, (block (layout hs) 3 (s+a) (s+b) d.val).rank := by
  let m := 2*a+b-2
  have hm : m+b = 2*s := by unfold m; omega
  let A := fun d : D => block (layout hs) 3 (s+a) (s+b) d.val
  let V := LinearMap.range (readRows A (sample s b m D))
  exact (grid_lower hs (by omega) (by omega) rfl V (grid_in_rows hs hm ha hD)).trans
    (readRows_rank A (sample s b m D))

end FQHEResearch.LaughlinE03