import FQHEResearch.JainA08GraphCenters

/-! Compute the exact total power supplied by same-center edges before summing. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Graph
variable {h r : ℕ} {π : Equiv.Perm (Vertex h r)}

noncomputable def fused (π : Equiv.Perm (Vertex h r)) (u v : Vertex h r) :=
  if center u = center v then wt (π u) (π v) else 0

noncomputable def cost (π : Equiv.Perm (Vertex h r)) : ℕ :=
  ∑ u, ∑ v, fused π u v

noncomputable def triple (π : Equiv.Perm (Vertex h r)) (s : Slot h r) (v : Vertex h r) :=
  (wt (π (coreA s)) (π v) + wt (π v) (π (coreA s))) +
  (wt (π (coreB s)) (π v) + wt (π v) (π (coreB s)))

private theorem sum_vertices (f : Vertex h r → ℕ) :
    (∑ u, f u) = (∑ s, (f (coreA s) + f (coreB s))) +
      ∑ i, (f (extraA i) + f (extraB i)) := by
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, coreA, coreB, extraA, extraB]
  omega

private theorem core_core (hp : Paired π) (s t : Slot h r) :
    (fused π (coreA s) (coreA t) + fused π (coreA s) (coreB t)) +
    (fused π (coreB s) (coreA t) + fused π (coreB s) (coreB t)) = 0 := by
  by_cases he : s = t
  · subst t
    simp [fused, wt_self, (hp s).1, (hp s).2]
  have hn := place_inj.ne he
  simp [fused, coreA, coreB, center, hn]

private theorem extra_extra (π : Equiv.Perm (Vertex h r)) (i j : Fin h) :
    (fused π (extraA i) (extraA j) + fused π (extraA i) (extraB j)) +
    (fused π (extraB i) (extraA j) + fused π (extraB i) (extraB j)) = 0 := by
  by_cases he : i = j
  · subst j
    simp [fused, wt_self, center_AB, (center_AB i i).symm]
  have ha : center (extraA i : Vertex h r) ≠ center (extraA j) := center_A_inj.ne he
  have hb : center (extraB i : Vertex h r) ≠ center (extraB j) := center_B_inj.ne he
  simp [fused, ha, hb, center_AB, (center_AB j i).symm]

private theorem core_extra (π : Equiv.Perm (Vertex h r)) (i : Fin h) :
    (∑ s, (((fused π (coreA s) (extraA i) + fused π (coreA s) (extraB i)) +
       (fused π (coreB s) (extraA i) + fused π (coreB s) (extraB i))) +
      ((fused π (extraA i) (coreA s) + fused π (extraA i) (coreB s)) +
       (fused π (extraB i) (coreA s) + fused π (extraB i) (coreB s))))) =
    triple π (small i) (extraA i) + if i.val = 0 then triple π big (extraB i) else 0 := by
  have hc (s : Slot h r) : center (coreA s) = place s := rfl
  have hd (s : Slot h r) : center (coreB s) = place s := rfl
  have he (s : Slot h r) : center (extraA i) = place s ↔ s = small i :=
    eq_comm.trans (center_extraA s i)
  have hf (s : Slot h r) : center (extraB i) = place s ↔ i.val = 0 ∧ s = big :=
    eq_comm.trans (center_extraB s i)
  by_cases hz : i.val = 0 <;>
    simp only [Finset.sum_add_distrib, triple, fused, hc, hd, he, hf, center_extraA, center_extraB,
      hz, true_and, false_and, if_true, if_false, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ] <;> omega

theorem cost_eq (hp : Paired π) :
    cost π = ∑ i, (triple π (small i) (extraA i) +
      if i.val = 0 then triple π big (extraB i) else 0) := by
  let f (s : Slot h r) (i : Fin h) :=
    (fused π (coreA s) (extraA i) + fused π (coreA s) (extraB i)) +
    (fused π (coreB s) (extraA i) + fused π (coreB s) (extraB i))
  let g (i : Fin h) (s : Slot h r) :=
    (fused π (extraA i) (coreA s) + fused π (extraA i) (coreB s)) +
    (fused π (extraB i) (coreA s) + fused π (extraB i) (coreB s))
  have A (s : Slot h r) :
      (∑ v, fused π (coreA s) v) + (∑ v, fused π (coreB s) v) = ∑ i, f s i := by
    rw [← Finset.sum_add_distrib, sum_vertices]
    simp only [f]
    rw [show (∑ t, ((fused π (coreA s) (coreA t) + fused π (coreB s) (coreA t)) +
       (fused π (coreA s) (coreB t) + fused π (coreB s) (coreB t)))) = 0 from
      Finset.sum_eq_zero (fun t _ => by have H := core_core hp s t; omega), zero_add]
    exact Finset.sum_congr rfl fun _ _ => by omega
  have B (i : Fin h) :
      (∑ v, fused π (extraA i) v) + (∑ v, fused π (extraB i) v) = ∑ s, g i s := by
    rw [← Finset.sum_add_distrib, sum_vertices]
    simp only [g]
    rw [show (∑ j, ((fused π (extraA i) (extraA j) + fused π (extraB i) (extraA j)) +
       (fused π (extraA i) (extraB j) + fused π (extraB i) (extraB j)))) = 0 from
      Finset.sum_eq_zero (fun j _ => by have H := extra_extra π i j; omega), add_zero]
    exact Finset.sum_congr rfl fun _ _ => by omega
  rw [cost, sum_vertices]
  simp only [A, B]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  exact core_extra π i

end FQHEResearch.JainA08Graph
