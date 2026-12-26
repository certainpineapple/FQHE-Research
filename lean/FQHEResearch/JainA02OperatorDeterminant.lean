import FQHEResearch.JainA02GlobalRaise
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped BigOperators
open Equiv Perm
namespace FQHEResearch.JainA02OperatorDeterminant

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]

abbrev Op (V : Type*) [AddCommGroup V] [Module ℂ V] := V→ₗ[ℂ]V

noncomputable def sweep (F : I→Op V) : List I→V→V
  | [],v=>v
  | i::l,v=>F i (sweep F l v)

theorem sweep_congr (F G : I→Op V) (l : List I) (h : ∀ i∈l,F i=G i) (v : V) :
    sweep F l v=sweep G l v := by
  induction l with
  | nil=>rfl
  | cons i l ih=>rw [sweep,sweep,h i (by simp),ih (fun j hj=>h j (by simp [hj]))]

theorem sweep_update_outside (F : I→Op V) (l : List I) (i : I) (A : Op V) (h : i∉l) (v : V) :
    sweep (Function.update F i A) l v=sweep F l v := by
  apply sweep_congr
  intro j hj
  have hne : j≠i := fun he=>h (by simpa [he] using hj)
  simp [Function.update_of_ne,hne]

theorem sweep_linear_at (F : I→Op V) (l : List I) (h : l.Nodup) (i : I) (hi : i∈l)
    (A B : Op V) (a b : ℂ) (v : V) :
    sweep (Function.update F i (a•A+b•B)) l v=
      a•sweep (Function.update F i A) l v+b•sweep (Function.update F i B) l v := by
  induction l with
  | nil=>simp at hi
  | cons j l ih=>
    have hnot: j∉l:=(List.nodup_cons.mp h).1
    have hl: l.Nodup:=(List.nodup_cons.mp h).2
    by_cases he : j=i
    · subst j
      simp only [sweep,Function.update_self]
      rw [sweep_update_outside F l i _ hnot,sweep_update_outside F l i _ hnot,sweep_update_outside F l i _ hnot]
      simp only [LinearMap.add_apply,LinearMap.smul_apply]
    · have hil : i∈l:=by simpa [Ne.symm he] using hi
      simp only [sweep,Function.update_noteq he]
      rw [ih hl hil,map_add,map_smul,map_smul]

theorem sweep_commutator (R : Op V) (F D : I→Op V) (l : List I) (hn : l.Nodup)
    (h : ∀ i v,R (F i v)=F i (R v)+D i v) (v : V) :
    R (sweep F l v)=sweep F l (R v)+
      ∑ i∈l.toFinset,sweep (Function.update F i (D i)) l v := by
  induction l with
  | nil=>simp [sweep]
  | cons j l ih=>
    have hj : j∉l:=(List.nodup_cons.mp hn).1
    have hl : l.Nodup:=(List.nodup_cons.mp hn).2
    rw [sweep,h j,ih hl,map_add,map_sum,List.toFinset_cons,Finset.sum_insert (by simpa using hj)]
    simp only [sweep,Function.update_self]
    rw [sweep_update_outside F l j _ hj]
    have he : (∑ i∈l.toFinset,(Function.update F i (D i) j) (sweep (Function.update F i (D i)) l v))=
        ∑ i∈l.toFinset,F j (sweep (Function.update F i (D i)) l v) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : j≠i:=fun e=>hj (e ▸ List.mem_toFinset.mp hi)
      simp [sweep,Function.update_noteq hne]
    rw [he]
    abel

noncomputable def signedSweep (F : I→I→Op V) (l : List I) (σ : Equiv.Perm I) (v : V) : V :=
  (((sign σ:ℤ):ℂ))•sweep (fun i=>F (σ i) i) l v

noncomputable def operatorDet (F : I→I→Op V) (l : List I) (v : V) : V :=
  ∑ σ : Equiv.Perm I,signedSweep F l σ v

/-- Operator determinant with duplicated rows is zero, even
without assuming every operator commutes. Pair permutations
differ by transposition of the equal row labels and have the
same actual operator sweep and opposite sign. -/
theorem duplicate_rows_zero (F : I→I→Op V) (l : List I) (v : V)
    (a b : I) (hne : a≠b) (heq : F a=F b) : operatorDet F l v=0 := by
  classical
  let e : Equiv.Perm I ≃ Equiv.Perm I :=
    Equiv.mulLeft (Equiv.swap a b)
  have he (σ : Equiv.Perm I) : signedSweep F l (e σ) v= -signedSweep F l σ v := by
    unfold signedSweep
    change (((sign ((Equiv.swap a b)*σ):ℤ):ℂ))•sweep (fun i=>F ((Equiv.swap a b) (σ i)) i) l v=_
    rw [map_mul,Equiv.Perm.sign_swap hne]
    have hr (i : I) : F ((Equiv.swap a b) (σ i)) i=F (σ i) i := by
      by_cases ha : σ i=a
      · rw [ha,Equiv.swap_apply_left,heq]
      · by_cases hb : σ i=b
        · rw [hb,Equiv.swap_apply_right,heq]
        · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    rw [sweep_congr _ _ _ (fun i _=>hr i)]
    push_cast
    simp
  unfold operatorDet
  have hz : (∑ σ : Equiv.Perm I,signedSweep F l σ v)=-(∑ σ : Equiv.Perm I,signedSweep F l σ v) := by
    calc
      _ = ∑ σ,signedSweep F l (e σ) v := (e.sum_comp _).symm
      _ = _ := by simp only [he,Finset.sum_neg_distrib]
  have htwo : (2:ℂ)•(∑ σ : Equiv.Perm I,signedSweep F l σ v)=0:=by rw [two_smul ℂ,← neg_eq_iff_add_eq_zero]; exact hz.symm
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

end FQHEResearch.JainA02OperatorDeterminant
