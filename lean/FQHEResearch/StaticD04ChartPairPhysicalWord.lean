import FQHEResearch.StaticD04ChartGuidingWord
import FQHEResearch.StaticD04AllOrderJet

/-! The four literal D05 contact coefficients are exactly the two
physical cyclotron slot expansions, leaving every spectator guiding
occupation untouched. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane MvPolynomial
open StaticD03.Chart
noncomputable section
variable {s : ℕ}

theorem set_pair_left {i j : Fin s} (hne : i≠j)
    (b : Pattern s) (a c : Bool) :
    StaticD05.setPair i j b a c i=a := by
  simp [StaticD05.setPair,hne]

@[simp] theorem set_pair_right (i j : Fin s)
    (b : Pattern s) (a c : Bool) :
    StaticD05.setPair i j b a c j=c := by
  simp [StaticD05.setPair]

theorem set_pair_update_left {i j : Fin s} (hne : i≠j)
    (b : Pattern s) (a c d : Bool) :
    Function.update (StaticD05.setPair i j b a c) i d =
      StaticD05.setPair i j b d c := by
  funext k
  by_cases hi : k=i <;> by_cases hj : k=j <;>
    simp [StaticD05.setPair,Function.update_apply,hi,hj,hne,hne.symm]

theorem set_pair_update_right (i j : Fin s)
    (b : Pattern s) (a c d : Bool) :
    Function.update (StaticD05.setPair i j b a c) j d =
      StaticD05.setPair i j b a d := by
  simp [StaticD05.setPair,Function.update_idem]

theorem pair_physical_coeff {i j : Fin s} (hne : i≠j)
    (F : Wave s) (b : Pattern s) (a c : Bool) :
    physicalOne i (physicalOne j F) (StaticD05.setPair i j b a c) =
      match a,c with
      | false,false => regular i j F b
      | true,false => leftBar i j F b
      | false,true => rightBar i j F b
      | true,true => F (StaticD05.setPair i j b true true) := by
  cases a <;> cases c <;>
    simp [physicalOne,set_pair_left hne,set_pair_update_left hne,
      set_pair_update_right,regular,leftBar,rightBar,map_sub]
  <;> ring

theorem pair_word_physical {i j : Fin s} (hne : i≠j) (w : Word s)
    (b : Pattern s) (a c : Bool) :
    (match a,c with
      | false,false => regular i j (guidingWord w) b
      | true,false => leftBar i j (guidingWord w) b
      | false,true => rightBar i j (guidingWord w) b
      | true,true => guidingWord w (StaticD05.setPair i j b true true)) =
      mixedWord {i,j} w (StaticD05.setPair i j b a c) := by
  rw [← pair_physical_coeff hne]
  change physicalOne i (physicalOne j (mixedWord ∅ w)) _ = _
  rw [physicalOne_mixedWord j ∅ (by simp)]
  change physicalOne i (mixedWord ({j} : Finset (Fin s)) w) _ = _
  rw [physicalOne_mixedWord i {j} (by simp [hne])]

theorem pair_word_factor {i j : Fin s} (hne : i≠j) (w : Word s)
    (b : Pattern s) (a c : Bool) :
    mixedWord {i,j} w (StaticD05.setPair i j b a c) =
      atom i (w i) a * atom j (w j) c *
        (∏ r∈(Finset.univ.erase i).erase j,guidingAtom r (w r) (b r)) := by
  classical
  unfold mixedWord
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩)]
  have he : ∏ r∈(Finset.univ.erase i).erase j,
        mixedAtom {i,j} w r (StaticD05.setPair i j b a c) =
      ∏ r∈(Finset.univ.erase i).erase j,guidingAtom r (w r) (b r) := by
    refine Finset.prod_congr rfl fun r hr=>?_
    have hj := (Finset.mem_erase.mp hr).1
    have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [mixedAtom,StaticD05.setPair,Function.update_apply,hi,hj]
  rw [he]
  simp [mixedAtom,set_pair_left hne,set_pair_right,mul_assoc]

end
end FQHEResearch.StaticD05.ChartBinding
