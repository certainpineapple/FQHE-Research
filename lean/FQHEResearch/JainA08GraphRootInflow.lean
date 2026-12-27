import FQHEResearch.JainA08GraphRootLead
import FQHEResearch.JainA08GraphRootPack

/-! The canonical labelling realizes all the root powers, even before
the two contributions to each ordinary site are added. -/

namespace FQHEResearch.JainA08Graph

variable {r : ℕ}

theorem site_zero (u v : Vertex 1 r) (he : site u = site v) : wt u v = 0 := by
  have hc : center u = center v ∧ offset u = offset v := by
    rcases u with ((a | i | j) | k) | ((a | i | j) | k) <;>
      rcases v with ((b | s | t) | l) | ((b | s | t) | l)
    all_goals simp [site,coreSite,lo,nearLo,mid,nearHi,hi,Fin.ext_iff,center,offset,place,small] at *
    all_goals omega
  exact identical_zero u v hc.1 hc.2

noncomputable def earlier (u v : Vertex 1 r) :=
  if site v < site u then wt u v + wt v u else 0

private theorem earlier_regular (u : Vertex 1 r) (j : Fin r) :
    earlier u (coreA (regular j)) + earlier u (coreB (regular j)) =
      if mid j < site u then 3 else 0 := by
  have he (a : Row 1 r) (ha : a ≠ .inl (regular j)) :
      (if index a < index (.inl (regular j)) then 2 else 0) +
      (if index (.inl (regular j)) < index a then 2 else 0) = 2 := by
    rw [same_wt,if_neg ha]
  unfold earlier
  rw [show site (coreA (regular j)) = mid j from rfl,show site (coreB (regular j)) = mid j from rfl]
  by_cases h : mid j < site u
  · simp only [if_pos h]
    rcases u with a | a
    · have ha : a ≠ .inl (regular j) := by rintro rfl; exact lt_irrefl (mid j) h
      have hs : left a ≠ regular j := by
        rcases a with a|i
        · exact fun e => ha (congrArg Sum.inl e)
        · simp [left,small,regular]
      simp [coreA,coreB,wt,he a ha,cross,hs,right,isSmall,regular]
    · have ha : a ≠ .inl (regular j) := by rintro rfl; exact lt_irrefl (mid j) h
      have hs : right a ≠ regular j := by
        rcases a with a|i
        · exact fun e => ha (congrArg Sum.inl e)
        · simp [right,big,regular]
      simp [coreA,coreB,wt,he a ha,cross,hs.symm,left,big,regular]
  · simp [h]

theorem site_incoming (u : Vertex 1 r) : incoming site u = occupation u := by
  have hm (j : Fin r) : (∑ i : Fin r, if mid i < mid j then 3 else 0) = j.val * 3 := by
    have e (i : Fin r) : mid i < mid j ↔ i < j := by simp only [mid,Fin.lt_def,Nat.add_lt_add_iff_left]
    simp only [e,← Finset.sum_filter]
    rw [show (Finset.univ.filter fun i => i < j) = Finset.Iio j by ext; simp]
    simp
  have hlo (j : Fin r) : ¬ mid j < nearLo := by simp [mid,nearLo,Fin.lt_def]
  have hhi (j : Fin r) : mid j < nearHi := by simp [mid,nearHi,Fin.lt_def]; omega
  have hh (j : Fin r) : mid j < hi := by simp [mid,hi,Fin.lt_def]; omega
  change (∑ v, earlier u v) = _
  rw [site_sum]
  simp only [earlier_regular]
  rcases u with ((⟨⟩ | i | j) | k) | ((⟨⟩ | i | j) | k)
  all_goals simp only [site, coreSite,hlo,hhi,hh,hm]
  all_goals simp [earlier, coreA,coreB,big,small,regular,extraA,extraB,site,coreSite,wt,
    same_wt,cross,occupation,left,right,isSmall,mid,lo,hi,nearLo,nearHi]
  all_goals simp only [Fin.lt_def,Fin.val_zero,Fin.val_one,show ∀ i : Fin 1, 0 = i from fun i => Subsingleton.elim 0 i]
  all_goals split_ifs <;> omega

end FQHEResearch.JainA08Graph
