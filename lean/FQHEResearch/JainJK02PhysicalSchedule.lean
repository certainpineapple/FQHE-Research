import FQHEResearch.JainJK02RebaseBlocks
import FQHEResearch.JainA02ActualSingletRows

namespace FQHEResearch.JainJK02PhysicalSchedule
open JainA02ActualSingletRows JainA02OperatorDeterminant
open JainJK02RebaseSequence JainJK02RebaseBlocks
open JainA02RelativeIdeal

variable {t : ℕ}

def U (j : Fin t) : Row t := (j.castSucc,true)
def Vnext (j : Fin t) : Row t := (j.succ,false)
def Vfirst (t : ℕ) : Row t := (0,false)
def Ulast (t : ℕ) : Row t := (Fin.last t,true)

noncomputable def interiorBlock (C q : ℂ) (j : Fin t) : Block (Row t) :=
  ⟨U j,Vnext j,by simp [U,Vnext],C⁻¹,C⁻¹,q⁻¹,-((j.val:ℂ)+1)*q⁻¹⟩

theorem U_ne_U {i j : Fin t} (h : i≠j) : U i≠U j := by
  intro he
  apply h
  exact Fin.ext (congrArg (fun r : Row t=>r.1.val) he)

theorem Vnext_ne_Vnext {i j : Fin t} (h : i≠j) : Vnext i≠Vnext j := by
  intro he
  apply h
  have hh:=congrArg (fun r : Row t=>r.1.val) he
  exact Fin.ext (by simpa [Vnext] using hh)

theorem interior_disjoint (C q : ℂ) {i j : Fin t} (h : i≠j) :
    ((interiorBlock C q i).r≠(interiorBlock C q j).r ∧
      (interiorBlock C q i).r≠(interiorBlock C q j).s) ∧
    ((interiorBlock C q i).s≠(interiorBlock C q j).r ∧
      (interiorBlock C q i).s≠(interiorBlock C q j).s) := by
  exact ⟨⟨U_ne_U h,by simp [interiorBlock,U,Vnext]⟩,
    ⟨by simp [interiorBlock,U,Vnext],Vnext_ne_Vnext h⟩⟩

theorem interior_at (C q : ℂ) (L : List (Fin t)) (hL : L.Nodup)
    (j : Fin t) (hj : j∈L) (F : Row t→Row t→Op (P (2*t+1))) :
    rebase (blocks (L.map (interiorBlock C q))) F (U j)=
      blockApply (interiorBlock C q j) F (U j) ∧
    rebase (blocks (L.map (interiorBlock C q))) F (Vnext j)=
      blockApply (interiorBlock C q j) F (Vnext j) := by
  induction L generalizing F with
  | nil=>simp at hj
  | cons i L ih=>
    have hi : i∉L := (List.nodup_cons.mp hL).1
    have htail : L.Nodup := (List.nodup_cons.mp hL).2
    rw [List.map_cons,blocks_cons,rebase_append]
    change rebase (blocks (L.map (interiorBlock C q))) (blockApply (interiorBlock C q i) F) (U j)=_ ∧
      rebase (blocks (L.map (interiorBlock C q))) (blockApply (interiorBlock C q i) F) (Vnext j)=_
    by_cases h : i=j
    · subst i
      have hR (B : Block (Row t)) (hB : B∈L.map (interiorBlock C q)) :
          U j≠B.r ∧ U j≠B.s := by
        obtain ⟨e,he,rfl⟩:=List.mem_map.mp hB
        have hje : j≠e := by intro hje; subst e; exact hi he
        exact (interior_disjoint C q hje).1
      have hS (B : Block (Row t)) (hB : B∈L.map (interiorBlock C q)) :
          Vnext j≠B.r ∧ Vnext j≠B.s := by
        obtain ⟨e,he,rfl⟩:=List.mem_map.mp hB
        have hje : j≠e := by intro hje; subst e; exact hi he
        exact (interior_disjoint C q hje).2
      exact ⟨blocks_other _ _ _ hR,blocks_other _ _ _ hS⟩
    · have hji : j≠i := fun hji=>h hji.symm
      have hjL : j∈L := by simpa [hji] using hj
      obtain ⟨hR,hS⟩:=ih htail hjL (blockApply (interiorBlock C q i) F)
      have hd := interior_disjoint C q hji
      constructor
      · rw [hR]
        change blockApply (interiorBlock C q j) (blockApply (interiorBlock C q i) F) (interiorBlock C q j).r=
          blockApply (interiorBlock C q j) F (interiorBlock C q j).r
        rw [blockApply_r,blockApply_r,blockApply_other _ _ _ hd.1.1 hd.1.2,
          blockApply_other _ _ _ hd.2.1 hd.2.2]
      · rw [hS]
        change blockApply (interiorBlock C q j) (blockApply (interiorBlock C q i) F) (interiorBlock C q j).s=
          blockApply (interiorBlock C q j) F (interiorBlock C q j).s
        rw [blockApply_s,blockApply_s,blockApply_other _ _ _ hd.1.1 hd.1.2,
          blockApply_other _ _ _ hd.2.1 hd.2.2]

end FQHEResearch.JainJK02PhysicalSchedule
