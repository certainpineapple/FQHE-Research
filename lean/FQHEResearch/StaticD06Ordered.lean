import FQHEResearch.StaticD06Attainment
import FQHEResearch.StaticD06Jets

/-! Ordered pairs, now including all inactive degrees beyond the cutoff. -/

namespace FQHEResearch.StaticD06
open StaticD03
noncomputable section

def active (p j : ℕ) : Amplitude → ℝ := if j < p then single p j else fun _ => 0

def ordered (p j k : ℕ) := joint (active p j) (active p k) (w j) (w k)

theorem active_form (p j : ℕ) : Form (active p j) := by
  unfold active
  split
  · exact single_form p j
  · exact ⟨continuous_const, by simp, fun _ => le_rfl⟩

theorem ordered_form (p j k : ℕ) : Form (ordered p j k) :=
  joint_form (active_form p j) (active_form p k) (w_pos j) (w_pos k)

theorem active_attained (p j : ℕ) :
    ∃ x ∈ oneLow, minimum (active p j) oneLow = active p j x := by
  unfold active
  split
  · obtain ⟨x,hx,hm,_⟩ := bounded_minimizer p j
    exact ⟨x,hx,hm⟩
  · exact ⟨bare,rfl,minimum_eq (S := oneLow) (x := bare) (q := fun _ => (0:ℝ)) rfl (fun _ _ => le_rfl)⟩

theorem ordered_flip (p j k : ℕ) (x : ProductAmplitude) :
    ordered p k j (flip x) = ordered p j k x := by
  unfold ordered joint flip
  rw [add_comm]

theorem ordered_inactive {p k : ℕ} (j : ℕ) (hk : p ≤ k) :
    ∃ x ∈ twoLow, minimum (ordered p j k) twoLow = ordered p j k x ∧
      ordered p j k x = (k.factorial : ℝ) * minimum (active p j) oneLow := by
  obtain ⟨y,hy,hm⟩ := active_attained p j
  have ht : tensor y bare ∈ twoLow := by
    change y 0 * (1:ℝ) = 1
    rw [mul_one]
    exact hy
  have he : ordered p j k (tensor y bare) =
      (k.factorial : ℝ) * minimum (active p j) oneLow := by
    rw [ordered, joint_tensor (active_form p j) (active_form p k), bare_mass, hm,
      show active p k bare = 0 by simp [active,not_lt.mpr hk], mul_zero, add_zero]
  refine ⟨_,ht,minimum_eq ht ?_,he⟩
  intro x hx
  rw [he,ordered,joint]
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun i _ =>
    mul_nonneg (w_pos j i).le ((active_form p k).nonneg _))
  rw [← w_zero]
  have hc : (fun i => x i 0) ∈ oneLow := hx
  refine le_trans (mul_le_mul_of_nonneg_left
    (minimum_le (fun a _ => (active_form p j).nonneg a) hc) (w_pos _ _).le) ?_
  exact Finset.single_le_sum (f := fun l => w k l * active p j (fun i => x i l))
    (fun l _ => mul_nonneg (w_pos _ _).le ((active_form p j).nonneg _)) (Finset.mem_univ _)

theorem ordered_swap (p j k : ℕ) :
    minimum (ordered p k j) twoLow = minimum (ordered p j k) twoLow := by
  unfold minimum
  congr 1
  ext y
  constructor <;> rintro ⟨x,hx,rfl⟩
  · exact ⟨flip x,hx,ordered_flip p k j x⟩
  · exact ⟨flip x,hx,ordered_flip p j k x⟩

theorem ordered_attained (p j k : ℕ) :
    ∃ x ∈ twoLow, minimum (ordered p j k) twoLow = ordered p j k x := by
  rcases lt_or_ge k p with hk | hk
  · rcases lt_or_ge j p with hj | hj
    · simpa only [ordered,active,if_pos hj,if_pos hk,coupled] using joint_attained p j k
    obtain ⟨x,hx,he,_⟩ := ordered_inactive k hj
    exact ⟨flip x,hx,(ordered_swap p k j).trans (he.trans (ordered_flip p k j x).symm)⟩
  obtain ⟨x,hx,he,_⟩ := ordered_inactive j hk
  exact ⟨x,hx,he⟩

end
end FQHEResearch.StaticD06
