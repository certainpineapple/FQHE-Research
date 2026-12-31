import FQHEResearch.ChargedF05Parameters

/-! W.H. At two centers the marker count at the first root determines
the other count. The sum of the marked positions interpolates any
table of counts after clearing exactly one center difference per mark. -/

open Finset
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {j : ℕ}

def gap (q : Chart 2 j) := q.w 0 - q.w 1

theorem gap_mem : (gap : Chart 2 j → ℂ) ∈ coeffs 2 j :=
  (coeffs _ _).sub_mem (center_mem 0) (center_mem 1)

def node (j a l : ℕ) (q : Chart 2 j) :=
  (marked q 1 - (j:ℂ)*q.w 1 - l*gap q) * ((a:ℂ)-l)⁻¹

theorem constant_mem {k : ℕ} (z : ℂ) :
    (fun _ : Chart k j => z) ∈ coeffs k j := (coeffs _ _).algebraMap_mem z

theorem node_mem (j a l : ℕ) : node j a l ∈ coeffs 2 j := by
  let A := coeffs 2 j
  exact A.mul_mem (A.sub_mem (A.sub_mem (marked_mem 1)
    (A.mul_mem (constant_mem _) (center_mem 1)))
    (A.mul_mem (constant_mem _) gap_mem)) (constant_mem _)

theorem node_eq (q : Chart 2 j) (a l : ℕ) :
    node j a l q = ((q.seen 0:ℂ)-l) * gap q * ((a:ℂ)-l)⁻¹ := by
  have he : (j:ℂ) = q.seen 0 + (q.seen 1:ℂ) := by
    exact_mod_cast (by simpa only [Fin.sum_univ_two] using q.count.symm :
      j = q.seen 0 + q.seen 1)
  simp only [node,he,marked,Fin.sum_univ_two,pow_one,gap]
  ring

theorem count_weight (g : ℕ → ℂ) :
    (fun q : Chart 2 j => gap q^j * g (q.seen 0)) ∈ coeffs 2 j := by
  let H (a : ℕ) := (fun _ : Chart 2 j => g a) *
    ∏ l ∈ (range (j+1)).erase a, node j a l
  have hh (a : ℕ) : H a ∈ coeffs 2 j :=
    (coeffs _ _).mul_mem (constant_mem _) (Subalgebra.prod_mem _ fun l _ => node_mem j a l)
  have he : (fun q : Chart 2 j => gap q^j * g (q.seen 0)) =
      ∑ a ∈ range (j+1), H a := by
    funext q
    have hc := q.count
    rw [Fin.sum_univ_two] at hc
    have hm : q.seen 0 ∈ range (j+1) := mem_range.mpr (by omega)
    rw [sum_apply,sum_eq_single_of_mem _ hm]
    · simp only [H,Pi.mul_apply,prod_apply]
      have hn (l) (hl : l ∈ (range (j+1)).erase (q.seen 0)) :
          node j (q.seen 0) l q = gap q := by
        rw [node_eq,mul_right_comm,mul_inv_cancel₀,one_mul]
        exact sub_ne_zero.mpr (Nat.cast_injective.ne (mem_erase.mp hl).1.symm)
      rw [prod_congr rfl hn,prod_const,card_erase_of_mem hm,card_range,Nat.add_sub_cancel,mul_comm]
    · intro a _ ha
      simp only [H,Pi.mul_apply,prod_apply]
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.mpr ⟨ha.symm,hm⟩)
        (by rw [node_eq,sub_self,zero_mul,zero_mul]))
  rw [he]
  exact Subalgebra.sum_mem _ (fun a _ => hh a)

end FQHEResearch.OrbitalWindow.Mark
