import FQHEResearch.JainA08GraphRootSites

/-! The exponent at a merged coordinate is the sum of the old exponents.
For the distinguished assignment, all cuts between merged sites are fixed. -/

namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08Squeeze
open FQHEResearch.JainA08RootLabel

variable {r m : ℕ}

theorem map_at {I J : Type*} [Fintype I] [DecidableEq J] (d : I →₀ ℕ) (q : I → J) (a : J) :
    Finsupp.mapDomain q d a = ∑ i, if q i = a then d i else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype]
  · simp [Finsupp.single_apply, eq_comm]
  · simp

noncomputable def packed (r : ℕ) : Site r →₀ ℕ :=
  Finsupp.mapDomain (@site r) (Finsupp.equivFunOnFinite.symm occupation)

theorem pack_root (h : m = 2*(r+3)) :
    Finsupp.mapDomain (cluster h) (rootLabel h 1) = packed r := by
  ext a
  rw [packed,map_at,map_at,← (seats h).sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  change (if cluster h (position h v) = a then rootLabel h 1 (position h v) else 0) = _
  rw [cluster_position,root_position]
  rfl

theorem site_sum {A : Type*} [AddCommMonoid A] (f : Vertex 1 r → A) :
    (∑ v, f v) = (f (coreA big) + f (coreB big)) + f (extraB 0) +
      (∑ j, (f (coreA (regular j)) + f (coreB (regular j)))) + f (extraA 0) +
      (f (coreA (small 0)) + f (coreB (small 0))) := by
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, big, small, regular, coreA, coreB,
    extraA, extraB, Finset.univ_unique, Finset.sum_singleton]
  change _ = (f (.inl (.inl (.inl default))) + f (.inr (.inl (.inl default)))) + _ + _ + _ + _
  ac_rfl

theorem pack_spec (h : m = 2*(r+3)) (d : Fin m →₀ ℕ) (a : Site r) :
    Finsupp.mapDomain (cluster h) d a =
      (if lo = a then d (position h (coreA big)) + d (position h (coreB big)) else 0) +
      (if nearLo = a then d (position h (extraB 0)) else 0) +
      (∑ j : Fin r, if mid j = a then d (position h (coreA (regular j))) +
        d (position h (coreB (regular j))) else 0) +
      (if nearHi = a then d (position h (extraA 0)) else 0) +
      (if hi = a then d (position h (coreA (small 0))) + d (position h (coreB (small 0)))
        else 0) := by
  rw [map_at,← (seats h).sum_comp, site_sum]
  have he (v : Vertex 1 r) : seats h v = position h v := rfl
  simp only [he,cluster_position,coreA,coreB,big,small,regular,extraA,extraB,site,coreSite,
    ite_add_ite,add_zero]

theorem pack_prefix (h : m = 2*(r+3)) (d : Fin m →₀ ℕ) {j : ℕ} (hj : j ≤ r) :
    prefixSum (Finsupp.mapDomain (cluster h) d) (2+j) = prefixSum d (3+2*j) := by
  unfold prefixSum
  simp only [map_at]
  rw [← Finset.sum_filter, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_ite_eq, Finset.mem_filter,Finset.mem_univ, true_and]
  obtain ⟨v,rfl⟩ := (seats h).surjective i
  have he : seats h v = position h v := rfl
  rw [he,cluster_position]
  rcases v with ((u | i | t) | k) | ((u | i | t) | k)
  all_goals simp only [position,site,coreSite,lo,nearLo,mid,nearHi,hi,Fin.val_zero,Fin.val_one]
  all_goals split_ifs <;> first | rfl | omega


theorem pack_read (h : m = 2*(r+3)) (d : Fin m →₀ ℕ) :
    let e := Finsupp.mapDomain (cluster h) d
    e lo = d (position h (coreA big)) + d (position h (coreB big)) ∧
    e nearLo = d (position h (extraB 0)) ∧
    (∀ j : Fin r, e (mid j) = d (position h (coreA (regular j))) +
        d (position h (coreB (regular j)))) ∧
    e nearHi = d (position h (extraA 0)) ∧
    e hi = d (position h (coreA (small 0))) + d (position h (coreB (small 0))) := by
  have hm (j k : Fin r) : mid j = mid k ↔ j = k := by
    simp [mid, Fin.ext_iff]
  have hml (j : Fin r) : mid j ≠ lo := by simp [mid,lo, Fin.ext_iff]
  have hmn (j : Fin r) : mid j ≠ nearLo := by simp [mid,nearLo, Fin.ext_iff]; omega
  have hmh (j : Fin r) : mid j ≠ nearHi := by simp [mid,nearHi, Fin.ext_iff]; omega
  have hmx (j : Fin r) : mid j ≠ hi := by simp [mid,hi, Fin.ext_iff]; omega
  have hn : (nearLo : Site r) ≠ nearHi := by simp [nearLo, nearHi, Fin.ext_iff]
  have ho : (nearLo : Site r) ≠ hi := by simp [nearLo, hi, Fin.ext_iff]
  have hp : (lo : Site r) ≠ nearHi := by simp [lo, nearHi, Fin.ext_iff]
  have hq : (lo : Site r) ≠ hi := by simp [lo, hi, Fin.ext_iff]
  have ht : (nearHi : Site r) ≠ hi := by simp [nearHi, hi]
  have hl : (lo : Site r) ≠ nearLo := by simp [lo,nearLo]
  simp only [pack_spec,true_and, and_true,
    hml,hmn,hmh,hmx,hm,hn,ho,hp,hq,ht,hl,Ne.symm hn,Ne.symm ho,Ne.symm hp,Ne.symm hq,
    Ne.symm ht,Ne.symm hl,fun j => Ne.symm (hml j),fun j => Ne.symm (hmn j),
    fun j => Ne.symm (hmh j),fun j => Ne.symm (hmx j), if_true,if_false,
    Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ, add_zero, zero_add]

  exact fun _ => trivial

theorem packed_spec :
    packed r lo = 0 ∧ packed r nearLo = 2 ∧
    (∀ j : Fin r, packed r (mid j) = 9 + 6*j.val) ∧
    packed r nearHi = 3*r+4 ∧ packed r hi = 6*r+12 := by
  have H := pack_read (m := 2*(r+3)) (r := r) rfl (rootLabel rfl 1)
  simp only [pack_root,root_position,coreA,coreB,big,small,regular,extraA,extraB,occupation] at H
  exact ⟨H.1, H.2.1, fun j => (H.2.2.1 j).trans (by omega), H.2.2.2.1, H.2.2.2.2.trans (by omega)⟩

end FQHEResearch.JainA08Graph
