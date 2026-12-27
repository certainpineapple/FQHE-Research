import FQHEResearch.ChargedB02QPCrossScalar

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedQPTrimerGroups (h : ℕ) (z : Fin h→ℂ) : List ChargedQPGroup :=
  List.ofFn (fun i=>⟨z i,3,132⟩)

noncomputable def chargedQPPairGroups (p : ℕ) (v : Fin (p+1)→ℂ) : List ChargedQPGroup :=
  List.ofFn (fun i=>⟨v i,2,4⟩)

theorem chargedQPTrimerScalar_list (h : ℕ) (z : Fin h→ℂ) (W : ℂ[X]) :
    chargedQPTrimerScalar h z W=chargedQPListScalar (chargedQPTrimerGroups h z) W := by
  induction h generalizing W with
  | zero => simp [chargedQPTrimerScalar,chargedQPTrimerGroups,chargedQPListScalar]
  | succ h ih =>
    simp only [chargedQPTrimerScalar,chargedQPTrimerGroups,List.ofFn_succ,
      chargedQPListScalar,ih,Fin.tail] <;> rfl

theorem chargedQPTrimerWeight_list (h : ℕ) (z : Fin h→ℂ) (W : ℂ[X]) :
    chargedQPTrimerWeight h z W=chargedQPListWeight (chargedQPTrimerGroups h z) W := by
  induction h generalizing W with
  | zero => simp [chargedQPTrimerWeight,chargedQPTrimerGroups,chargedQPListWeight]
  | succ h ih =>
    simp only [chargedQPTrimerWeight,chargedQPTrimerGroups,List.ofFn_succ,chargedQPListWeight,ih,Fin.tail] <;> rfl

theorem chargedQPLowerPairScalar_list (p : ℕ) (v : Fin (p+1)→ℂ) (W : ℂ[X]) :
    chargedQPLowerPairScalar p v W=chargedQPListScalar (chargedQPPairGroups p v) W := by
  induction p generalizing W with
  | zero => simp [chargedQPLowerPairScalar,chargedQPPairGroups,List.ofFn_succ,chargedQPListScalar]
  | succ p ih =>
    simp only [chargedQPLowerPairScalar,chargedQPPairGroups,List.ofFn_succ,chargedQPListScalar,ih,Fin.tail] <;> rfl

theorem chargedQPAllTrimerScalar_list (h : ℕ) (z : Fin (h+1)→ℂ) (W : ℂ[X]) :
    chargedQPAllTrimerScalar h z W=chargedQPListScalar (chargedQPTrimerGroups (h+1) z) W := by
  induction h generalizing W with
  | zero => simp [chargedQPAllTrimerScalar,chargedQPTrimerGroups,List.ofFn_succ,chargedQPListScalar]
  | succ h ih =>
    simp only [chargedQPAllTrimerScalar,chargedQPTrimerGroups,List.ofFn_succ,chargedQPListScalar,ih,Fin.tail] <;> rfl

/-- Actual group vector in the physical center order, h trimers then
p+1 pairs, matching the exact low determinant center list. -/
noncomputable def chargedQPTrimerPairGroups (p : ℕ) :
    (h : ℕ)→(Fin h→ℂ)→(Fin (p+1)→ℂ)→Fin (p+1+h)→ChargedQPGroup
  | 0,_,v=>fun i=>⟨v i,2,4⟩
  | h+1,z,v=>Fin.cons ⟨z 0,3,132⟩ (chargedQPTrimerPairGroups p h (Fin.tail z) v)

theorem chargedQPTrimerPairGroups_list (p h : ℕ) (z : Fin h→ℂ) (v : Fin (p+1)→ℂ) :
    List.ofFn (chargedQPTrimerPairGroups p h z v)=
      chargedQPTrimerGroups h z++chargedQPPairGroups p v := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [chargedQPTrimerPairGroups,List.ofFn_succ,Fin.cons_zero,Fin.tail,
      chargedQPTrimerGroups,List.cons_append,ih,Fin.cons_succ]
    exact congrArg (List.cons (⟨z 0,3,132⟩ : ChargedQPGroup)) (ih (Fin.tail z))

theorem chargedQPTrimerPairGroups_center (p h : ℕ) (z : Fin h→ℂ) (v : Fin (p+1)→ℂ)
    (i : Fin (p+1+h)) :
    (chargedQPTrimerPairGroups p h z v i).center=chargedQPGroupCenters (p+1) h z v i := by
  induction h with
  | zero => rfl
  | succ h ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      simp only [chargedQPTrimerPairGroups,chargedQPGroupCenters,Fin.cons_succ,ih]

theorem chargedQPTrimerPairGroups_factor (p h : ℕ) (z : Fin h→ℂ) (v : Fin (p+1)→ℂ) :
    (∏ i,(chargedQPTrimerPairGroups p h z v i).factor)=132^h*4^(p+1) := by
  induction h with
  | zero => simp [chargedQPTrimerPairGroups]
  | succ h ih =>
    let g : Fin ((p+1+h)+1)→ℂ := fun i=>(chargedQPTrimerPairGroups p (h+1) z v i).factor
    change (∏ i,g i)=_
    rw [Fin.prod_univ_succ g]
    change (132:ℂ)*(∏ i : Fin (p+1+h),(chargedQPTrimerPairGroups p h (Fin.tail z) v i).factor)=_
    rw [ih (Fin.tail z),pow_succ]
    ring

/-- Combine the mixed physical cross scalar with Δ² of the actual
lower covector determinant. The full pair exponent is 2r_i r_j+2. -/
theorem chargedQPGroupCross_times_vandermonde_sq {n : ℕ} (g : Fin n→ChargedQPGroup) :
    ((∏ i : Fin n,∏ j : Fin n,
        if i<j then ((g j).center-(g i).center)^(2*(g i).size*(g j).size) else 1)*
      (Matrix.vandermonde (fun i=>(g i).center)).det^2)=
      ∏ i : Fin n,∏ j : Fin n,
        if i<j then ((g j).center-(g i).center)^(2*(g i).size*(g j).size+2) else 1 := by
  classical
  have hd : (Matrix.vandermonde (fun i=>(g i).center)).det=
      ∏ i : Fin n,∏ j : Fin n,if i<j then (g j).center-(g i).center else 1 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_congr rfl
    intro i hi
    have he : (Finset.univ : Finset (Fin n)).filter (fun j=>i<j)=Finset.Ioi i := by
      ext j
      simp
    rw [←he,Finset.prod_filter]
  rw [hd,pow_two,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hij : i<j
  · simp only [hij,if_true,pow_add,pow_two]
  · simp [hij]

/-- Exact physical mixed scalar times center Δ², as literal original
Eq9 cross power and constant independent of high-shell occupation. -/
theorem chargedQPTrimerPairScalar_cross (p h : ℕ) (z : Fin h→ℂ) (v : Fin (p+1)→ℂ) :
    (chargedQPTrimerScalar h z 1*chargedQPLowerPairScalar p v (chargedQPTrimerWeight h z 1))*
        (Matrix.vandermonde (chargedQPGroupCenters (p+1) h z v)).det^2=
      (132^h*4^(p+1):ℂ)*∏ i : Fin (p+1+h),∏ j : Fin (p+1+h),
        if i<j then
          ((chargedQPTrimerPairGroups p h z v j).center-(chargedQPTrimerPairGroups p h z v i).center)^
            (2*(chargedQPTrimerPairGroups p h z v i).size*(chargedQPTrimerPairGroups p h z v j).size+2)
        else 1 := by
  rw [chargedQPTrimerScalar_list,chargedQPLowerPairScalar_list,chargedQPTrimerWeight_list,
    ←chargedQPListScalar_append,←chargedQPTrimerPairGroups_list,chargedQPListScalar_one_ofFn,
    chargedQPTrimerPairGroups_factor]
  have he : (fun i=> (chargedQPTrimerPairGroups p h z v i).center)=chargedQPGroupCenters (p+1) h z v := by
    funext i
    exact chargedQPTrimerPairGroups_center p h z v i
  rw [←he,mul_assoc,chargedQPGroupCross_times_vandermonde_sq]

end FQHEResearch
