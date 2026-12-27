import FQHEResearch.ChargedB02QPAllTrimerOccupiedReadout

namespace FQHEResearch
open Polynomial
open scoped BigOperators

structure ChargedQPGroup where
  center : ℂ
  size : ℕ
  factor : ℂ

noncomputable def chargedQPListWeight : List ChargedQPGroup→ℂ[X]→ℂ[X]
  | [],W=>W
  | g::l,W=>chargedQPListWeight l (W*(X-C g.center)^(2*g.size))

noncomputable def chargedQPListScalar : List ChargedQPGroup→ℂ[X]→ℂ
  | [],_=>1
  | g::l,W=>g.factor*(W.eval g.center)^g.size*
      chargedQPListScalar l (W*(X-C g.center)^(2*g.size))

/-- Exact between-group product: each earlier group's center
contributes power 2 r_i r_j to every later group. -/
noncomputable def chargedQPListCross : List ChargedQPGroup→ℂ
  | []=>1
  | g::l=>((l.map (fun v=>(v.center-g.center)^(2*g.size*v.size))).prod)*
      chargedQPListCross l

private theorem chargedQPListProd_mul {I : Type*} (l : List I) (f g : I→ℂ) :
    (l.map (fun i=>f i*g i)).prod=(l.map f).prod*(l.map g).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.prod_cons,ih]; ring

/-- Exact scalar accumulated by actual group extraction, including
prior arbitrary W and the pairwise cross product. -/
theorem chargedQPListScalar_exact (l : List ChargedQPGroup) (W : ℂ[X]) :
    chargedQPListScalar l W=(l.map ChargedQPGroup.factor).prod*
      (l.map (fun g=>(W.eval g.center)^g.size)).prod*chargedQPListCross l := by
  induction l generalizing W with
  | nil => simp [chargedQPListScalar,chargedQPListCross]
  | cons g l ih =>
    rw [chargedQPListScalar,ih]
    simp only [List.map_cons,List.prod_cons,chargedQPListCross]
    have he : (l.map (fun v=>((W*(X-C g.center)^(2*g.size)).eval v.center)^v.size)).prod =
        (l.map (fun v=>(W.eval v.center)^v.size)).prod*
        (l.map (fun v=>(v.center-g.center)^(2*g.size*v.size))).prod := by
      simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,mul_pow,←pow_mul]
      exact chargedQPListProd_mul l _ _
    rw [he]
    ring

theorem chargedQPListScalar_append (l m : List ChargedQPGroup) (W : ℂ[X]) :
    chargedQPListScalar (l++m) W=
      chargedQPListScalar l W*chargedQPListScalar m (chargedQPListWeight l W) := by
  induction l generalizing W with
  | nil => simp [chargedQPListScalar,chargedQPListWeight]
  | cons g l ih =>
    simp only [List.cons_append,chargedQPListScalar,chargedQPListWeight,ih]
    ring

private theorem chargedQPListMap_ofFn {I J : Type*} {n : ℕ} (f : Fin n→I) (g : I→J) :
    (List.ofFn f).map g=List.ofFn (fun i=>g (f i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ,List.map_cons,ih,Fin.tail]

private theorem chargedQPListProd_ofFn {n : ℕ} (f : Fin n→ℂ) :
    (List.ofFn f).prod=∏ i,f i := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ,ih,Fin.tail]

/-- Literal original cross product over i<j, with all group sizes and
center order retained. No analytic or asymptotic equivalence. -/
theorem chargedQPListCross_ofFn {n : ℕ} (g : Fin n→ChargedQPGroup) :
    chargedQPListCross (List.ofFn g)=
      ∏ i : Fin n,∏ j : Fin n,
        if i<j then ((g j).center-(g i).center)^(2*(g i).size*(g j).size) else 1 := by
  classical
  induction n with
  | zero => simp [chargedQPListCross]
  | succ n ih =>
    rw [List.ofFn_succ,chargedQPListCross,chargedQPListMap_ofFn,chargedQPListProd_ofFn,ih]
    rw [Fin.prod_univ_succ]
    have hhead : (∏ j : Fin (n+1),
        if (0:Fin (n+1))<j then ((g j).center-(g 0).center)^(2*(g 0).size*(g j).size) else 1)=
        ∏ j : Fin n,((g j.succ).center-(g 0).center)^(2*(g 0).size*(g j.succ).size) := by
      rw [Fin.prod_univ_succ]
      simp
    rw [hhead]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Fin.prod_univ_succ]
    simp only [Fin.not_lt_zero,if_false,one_mul,Fin.succ_lt_succ_iff,Fin.tail]

/-- The actual scalar at W=1, in literal original product form. -/
theorem chargedQPListScalar_one_ofFn {n : ℕ} (g : Fin n→ChargedQPGroup) :
    chargedQPListScalar (List.ofFn g) 1=
      (∏ i,(g i).factor)*
      (∏ i : Fin n,∏ j : Fin n,
        if i<j then ((g j).center-(g i).center)^(2*(g i).size*(g j).size) else 1) := by
  rw [chargedQPListScalar_exact,chargedQPListCross_ofFn]
  simp only [chargedQPListMap_ofFn,chargedQPListProd_ofFn,eval_one,one_pow,Finset.prod_const_one,mul_one]

end FQHEResearch
