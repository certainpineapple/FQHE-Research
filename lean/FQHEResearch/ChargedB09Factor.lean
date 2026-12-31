import FQHEResearch.ChargedB09Orbital

/-! A checked change of rows on a single angular diagonal. The
integer numerators are only suggestions. The kernel verifies all
fifteen input powers and the admissibility of every source orbital. -/

namespace FQHEResearch.ChargedB09

structure Family where
  value : ℕ → Diagonal
  valid : ℕ → Bool

abbrev Factors := ℤ × List Term

def agrees (a : Diagonal) (f : Family) (w : Factors) :=
  w.1 != 0 && w.2.all (fun t => f.valid t.1 && (f.value t.1).shift == a.shift) &&
    (List.range 15).all (fun i =>
      let j := i + a.shift
      j < 0 || 17 < j ||
        w.1 * a.values i == (w.2.map fun t => t.2 * (f.value t.1).values i).sum)

noncomputable def rowSum (f : Family) (l : List Term) : Operator :=
  (l.map fun t => (t.2:ℂ) • (f.value t.1).op).sum

private theorem sum_entry (a : Diagonal) (f : Family) (l : List Term)
    (hs : ∀ t ∈ l, (f.value t.1).shift = a.shift) (i : Fin 15) (j : Fin 18) :
    rowSum f l i j = if (j.val:ℤ) = i.val + a.shift then
      (((l.map fun t => t.2 * (f.value t.1).values i).sum : ℤ) : ℂ) else 0 := by
  induction l with
  | nil => simp [rowSum]
  | cons t l ih =>
    have he : rowSum f (t::l) = (t.2:ℂ) • (f.value t.1).op + rowSum f l := by
      rw [rowSum,rowSum,List.map_cons,List.sum_cons]
    rw [he,Pi.add_apply,Pi.add_apply,ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))]
    simp only [Pi.smul_apply,smul_eq_mul,Diagonal.op,hs t List.mem_cons_self,
      List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul]
    split <;> simp

theorem agrees_mem {a : Diagonal} {f : Family} {w : Factors}
    (h : agrees a f w = true) (U : Submodule ℂ Operator)
    (hu : ∀ r, f.valid r = true → (f.value r).op ∈ U) : a.op ∈ U := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true] at h
  have hm : rowSum f w.2 ∈ U := by
    unfold rowSum
    apply U.toAddSubmonoid.list_sum_mem
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    exact U.smul_mem _ (hu t.1 (h.1.2 t ht).1)
  have he : (w.1 : ℂ) • a.op = rowSum f w.2 := by
    funext i j
    rw [sum_entry a _ _ (fun t ht => (h.1.2 t ht).2)]
    simp only [Pi.smul_apply,smul_eq_mul,Diagonal.op]
    split
    · next hj =>
      have hh := h.2 i (List.mem_range.mpr i.isLt)
      simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
      have hx := hh.resolve_left (by omega)
      rw [← hx,Int.cast_mul]
    · exact mul_zero _
  exact (U.smul_mem_iff (show (w.1:ℂ) ≠ 0 by exact_mod_cast h.1.1)).mp (he.symm ▸ hm)

def shells (d : ℕ) (z : ℤ) : Family where
  value l := orbital l ((l:ℤ)+z).toNat
  valid l := l ≤ d && 0 ≤ (l:ℤ)+z && (l:ℤ)+z ≤ 3+2*l

def modes (d : ℕ) (z : ℤ) : Family where
  value b := spinor d b ((b:ℤ)+z).toNat
  valid b := b ≤ d && 0 ≤ (b:ℤ)+z && (b:ℤ)+z ≤ 3+d

end FQHEResearch.ChargedB09
