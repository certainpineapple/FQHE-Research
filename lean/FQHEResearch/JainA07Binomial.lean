import FQHEResearch.JainA07Differential

/-! The coefficient matrix in Eq. (98). The source configuration
v is u−h, so the gap records the number of steps. Entries beyond
the lower boundary of any orbital vanish. -/

namespace FQHEResearch.JainA07
open JainA02PhysicalAdjoint

variable {k M : ℕ}

noncomputable def orbital (a b : Fin (M+1)) : ℂ :=
  if b.val ≤ a.val then ((M-b.val).choose (a.val-b.val):ℂ) else 0

def gap (u v : Config k M) := ∑ i, ((u i).val - (v i).val)

noncomputable def kernel (u v : Config k M) (r : ℕ) : ℂ :=
  if gap u v = r then ∏ i, orbital (u i) (v i) else 0

theorem orbital_step (a b c : Fin (M+1)) (hc : c.val = b.val+1) (h : b.val < a.val) :
    orbital a c * ((M:ℂ)-b.val) = ((a.val-b.val:ℕ):ℂ) * orbital a b := by
  have hle : b.val ≤ M := Nat.le_of_lt_succ b.isLt
  rw [orbital,orbital,if_pos (by omega),if_pos h.le,← Nat.cast_sub hle]
  have he := Nat.succ_mul_choose_eq (M-c.val) (a.val-c.val)
  rw [show (M-c.val).succ = M-b.val by omega,
    show (a.val-c.val).succ = a.val-b.val by omega] at he
  rw [mul_comm,mul_comm ((a.val-b.val:ℕ):ℂ)]
  exact_mod_cast he

theorem kernel_zero (u v : Config k M) : kernel u v 0 = if u = v then 1 else 0 := by
  by_cases he : u = v
  · subst v
    simp [kernel,orbital,gap]
  rw [if_neg he,kernel]
  split
  · rename_i hg
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    have hle : (u i).val - (v i).val ≤ gap u v :=
      Finset.single_le_sum (f := fun j => (u j).val - (v j).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [orbital,if_neg (by omega)]
  · rfl

theorem kernel_slot (u v w : Config k M) (r : ℕ) (i : Fin (k+1))
    (hw : sameOutside i v w) (hc : (w i).val = (v i).val+1) :
    kernel u w r * ((M:ℂ)-(v i).val) =
      (((u i).val-(v i).val:ℕ):ℂ) * kernel u v (r+1) := by
  have hp : (∏ j ∈ Finset.univ.erase i, orbital (u j) (w j)) =
      ∏ j ∈ Finset.univ.erase i, orbital (u j) (v j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [hw j (Finset.mem_erase.mp hj).1]
  by_cases h : (v i).val < (u i).val
  · have hg : gap u v = gap u w + 1 := by
      have he : (∑ j ∈ Finset.univ.erase i, ((u j).val - (v j).val)) =
          ∑ j ∈ Finset.univ.erase i, ((u j).val - (w j).val) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hw j (Finset.mem_erase.mp hj).1]
      rw [gap,gap,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => (u j).val - (w j).val) (Finset.mem_univ i),he]
      omega
    simp only [kernel,hg,Nat.add_right_cancel_iff]
    split
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => orbital (u j) (v j)) (Finset.mem_univ i),
        hp,mul_right_comm,orbital_step _ _ _ hc h,mul_assoc]
    · rw [zero_mul,mul_zero]
  · have hw0 : orbital (u i) (w i) = 0 := by rw [orbital,if_neg (by omega)]
    rw [show (u i).val - (v i).val = 0 by omega,Nat.cast_zero,zero_mul,kernel,
      Finset.prod_eq_zero (Finset.mem_univ i) hw0,ite_self,zero_mul]

end FQHEResearch.JainA07