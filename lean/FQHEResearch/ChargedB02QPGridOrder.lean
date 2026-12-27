import FQHEResearch.ChargedB02QPGridTrimers

namespace FQHEResearch

/-- Every electron is visited exactly once in the collision-ordered
Slater projection. This gives the physical tensor bridge both of its
list hypotheses, even in the absence of any pairs. -/
theorem chargedB02QPTrimerList_perm (m h : ℕ) :
    (chargedQPTrimerList m h).Perm (List.finRange (m+3*h+1)) := by
  induction h with
  | zero => exact List.Perm.refl _
  | succ h ih =>
    let e := fun i : Fin (m+3*h+1)=>i.succ.succ.succ
    change ((chargedQPTrimerList m h).map e++[0,1,2]).Perm
      (List.finRange (m+3*h+1+1+1+1))
    refine (List.perm_append_comm).trans ?_
    have he : List.finRange (m+3*h+1+1+1+1)=
        [0,1,2]++(List.finRange (m+3*h+1)).map e := by
      rw [List.finRange_succ_eq_map,List.finRange_succ_eq_map,List.finRange_succ_eq_map]
      simp only [List.map_cons,List.map_map,List.cons_append,List.nil_append]
      rfl
    rw [he]
    exact List.Perm.append_left _ (ih.map e)

end FQHEResearch
