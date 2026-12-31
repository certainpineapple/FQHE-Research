import FQHEResearch.StaticD05CyclotronSlots
import FQHEResearch.StaticD03WordWave

/-! Exact conversion from original D03 physical orbital words
to D05 guiding-coordinate waves. Each occupied LL1 slot is acted
on by zbar−∂ once, no projection or normalization is postulated. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane MvPolynomial
open StaticD03.Chart
noncomputable section
variable {s : ℕ}

def guidingAtom (i : Fin s) (o : Orb) (b : Bool) : P s :=
  if b=o.1 then X i ^ o.2 else 0

def mixedAtom (T : Finset (Fin s)) (w : Word s) (i : Fin s) (b : Pattern s) : P s :=
  if i∈T then atom i (w i) (b i) else guidingAtom i (w i) (b i)

def mixedWord (T : Finset (Fin s)) (w : Word s) : Wave s :=
  fun b=>∏ i, mixedAtom T w i b

def guidingWord (w : Word s) : Wave s := mixedWord ∅ w

private theorem mixed_atom_away {i j : Fin s} (hne : j≠i) (T : Finset (Fin s))
    (w : Word s) (b : Pattern s) :
    pderiv i (mixedAtom T w j b)=0 := by
  unfold mixedAtom guidingAtom atom scalar
  split_ifs <;> simp [pderiv_C_mul,pderiv_pow,pderiv_X,Pi.single_apply,Ne.symm hne]

private theorem product_away {i : Fin s} (T : Finset (Fin s)) (w : Word s)
    (b : Pattern s) (I : Finset (Fin s)) (hi : i∉I) :
    pderiv i (∏ j∈I,mixedAtom T w j b)=0 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    have hji : j≠i := fun h=>hi (h ▸ Finset.mem_insert_self j I)
    have hI : i∉I := fun h=>hi (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hj,pderiv_mul,mixed_atom_away hji,ih hI]
    simp

private theorem guiding_atom_physical (i : Fin s) (o : Orb) (b : Bool) :
    (if b=true then guidingAtom i o b
      else guidingAtom i o b-pderiv i (guidingAtom i o true))=atom i o b := by
  obtain ⟨a,r⟩ := o
  cases a <;> cases b <;>
    simp [guidingAtom,atom,scalar,side,top,c,powers,StaticD03.Chart.coeff,pderiv_pow,pderiv_X,Pi.single_apply,map_natCast]
  <;> ring

theorem physicalOne_mixedWord (i : Fin s) (T : Finset (Fin s)) (hi : i∉T)
    (w : Word s) : physicalOne i (mixedWord T w)=mixedWord (insert i T) w := by
  classical
  funext b
  let V : P s := ∏ j∈(Finset.univ.erase i),mixedAtom T w j b
  have hV : pderiv i V=0 := product_away T w b _ (by simp)
  have hprod : mixedWord T w b=guidingAtom i (w i) (b i)*V := by
    unfold mixedWord
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp [mixedAtom,hi,V]
  have hupdate : mixedWord T w (Function.update b i true)=guidingAtom i (w i) true*V := by
    unfold mixedWord
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have he : ∏ j∈(Finset.univ.erase i),mixedAtom T w j (Function.update b i true)=V := by
      unfold V
      refine Finset.prod_congr rfl fun j hj=>?_
      have hj' := (Finset.mem_erase.mp hj).1
      simp [mixedAtom,guidingAtom,Function.update_apply,hj']
    rw [he]
    simp [mixedAtom,hi]
  have htarget : mixedWord (insert i T) w b=atom i (w i) (b i)*V := by
    unfold mixedWord
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have he : ∏ j∈(Finset.univ.erase i),mixedAtom (insert i T) w j b=V := by
      unfold V
      refine Finset.prod_congr rfl fun j hj=>?_
      have hj' := (Finset.mem_erase.mp hj).1
      simp [mixedAtom,Finset.mem_insert,hj']
    rw [he]
    simp [mixedAtom]
  rw [htarget]
  unfold physicalOne
  rw [hprod,hupdate,pderiv_mul,hV,mul_zero,add_zero]
  rw [← guiding_atom_physical i (w i) (b i)]
  split_ifs <;> ring

theorem physicalSlots_guidingWord (l : List (Fin s)) (hl : l.Nodup) (w : Word s) :
    physicalSlots l (guidingWord w)=mixedWord l.toFinset w := by
  classical
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hn := List.nodup_cons.mp hl
    change physicalOne i (physicalSlots l (guidingWord w))=mixedWord (i::l).toFinset w
    rw [ih hn.2,List.toFinset_cons]
    exact physicalOne_mixedWord i l.toFinset (by simpa using hn.1) w

theorem physicalSlots_all_word (w : Word s) :
    physicalSlots (List.finRange s) (guidingWord w)=productWave w := by
  rw [physicalSlots_guidingWord _ (List.nodup_finRange s)]
  funext b
  unfold mixedWord productWave
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [mixedAtom,List.mem_finRange]

end
end FQHEResearch.StaticD05.ChartBinding
