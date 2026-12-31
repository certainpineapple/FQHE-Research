import FQHEResearch.StaticD06Ordered
import FQHEResearch.StaticD06Complex

/-! Two disjoint contacts on the full complex product of the scaled bases.
The spectator metrics are those of (D.41), without the factorial multipliers. -/

namespace FQHEResearch.StaticD06
open StaticD03
noncomputable section

def G (j : ℕ) (i : I) : ℝ := metric j i

def jointEnergy (p j k : ℕ) :=
  joint (jetEnergy p j) (jetEnergy p k) (G j) (G k)

theorem jet_active (p j : ℕ) (x : Amplitude) :
    jetEnergy p j x = (scale p / j.factorial) * active p j x := by
  rcases lt_or_ge j p with h | h
  · rw [pair_contact h,active,if_pos h]
    ring
  · rw [pair_cutoff h,active,if_neg (not_lt.mpr h),mul_zero]

theorem joint_ordered (p j k : ℕ) (x : ProductAmplitude) :
    jointEnergy p j k x =
      (scale p / ((j.factorial:ℝ)*k.factorial)) * ordered p j k x := by
  have hj := fact_pos j
  have hk := fact_pos k
  unfold jointEnergy ordered joint
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
    rw [jet_active,G,w,weight,Int.cast_mul,Int.cast_natCast] <;> field_simp <;> ring

def pairMinimum (p j : ℕ) (z : ℂ) :=
  minimum (extend (jetEnergy p j)) (fiber (fun x : Amplitude => x 0) z)

def productMinimum (p j k : ℕ) (z : ℂ) :=
  minimum (extend (jointEnergy p j k)) (fiber (fun x : ProductAmplitude => x 0 0) z)

def localExcess (p j k : ℕ) (z : ℂ) :=
  productMinimum p j k z - pairMinimum p j z - pairMinimum p k z

theorem pairMinimum_eq (p j : ℕ) (z : ℂ) :
    pairMinimum p j z =
      (scale p / j.factorial) * (‖z‖^2 * minimum (active p j) oneLow) := by
  have he : extend (jetEnergy p j) =
      fun y => (scale p / j.factorial) * extend (active p j) y := by
    funext y
    rw [extend,jet_active,jet_active,extend,mul_add]
  rw [pairMinimum,he]
  exact scaled_minimum (read := fun x : Amplitude => x 0) (active_form p j) (fun _ _ => rfl)
    (active_attained p j) z (div_nonneg (scale_pos p).le (fact_pos j).le)

theorem productMinimum_eq (p j k : ℕ) (z : ℂ) :
    productMinimum p j k z =
      (scale p / ((j.factorial:ℝ)*k.factorial)) * (‖z‖^2 * minimum (ordered p j k) twoLow) := by
  have he : extend (jointEnergy p j k) =
      fun y => (scale p / ((j.factorial:ℝ)*k.factorial)) * extend (ordered p j k) y := by
    funext y
    rw [extend,joint_ordered,joint_ordered,extend,mul_add]
  rw [productMinimum,he]
  exact scaled_minimum (read := fun x : ProductAmplitude => x 0 0) (ordered_form p j k) (fun _ _ => rfl)
    (ordered_attained p j k) z
    (div_nonneg (scale_pos p).le (mul_pos (fact_pos j) (fact_pos k)).le)

theorem local_swap (p j k : ℕ) (z : ℂ) :
    localExcess p k j z = localExcess p j k z := by
  rw [localExcess,localExcess,productMinimum_eq,productMinimum_eq,ordered_swap]
  ring

theorem local_cutoff {p k : ℕ} (j : ℕ) (hk : p ≤ k) (z : ℂ) :
    localExcess p j k z = 0 := by
  obtain ⟨_,_,he,hv⟩ := ordered_inactive j hk
  have hz : minimum (active p k) oneLow = 0 := by
    obtain ⟨x,_,hx⟩ := active_attained p k
    rw [hx,active,if_neg (not_lt.mpr hk)]
  rw [localExcess,productMinimum_eq,pairMinimum_eq,pairMinimum_eq,he,hv,hz]
  have hk' := fact_pos k
  have hj := fact_pos j
  field_simp
  ring

theorem local_value {p j k : ℕ} (hj : j < p) (hk : k < p) (z : ℂ) :
    localExcess p j k z = ‖z‖^2 * (scale p * excess p j k) := by
  rw [localExcess,productMinimum_eq,pairMinimum_eq,pairMinimum_eq,excess,together,e,e]
  simp only [ordered,coupled,active,if_pos hj,if_pos hk]
  ring

end
end FQHEResearch.StaticD06
