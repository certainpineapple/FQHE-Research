import FQHEResearch.ChargedB02PowerTripleTail

namespace FQHEResearch.PowerQP
open MvPolynomial

private theorem rows_tail (p : ℕ) {I : Type*} {q : ℕ}
    (A B C : I→Polynomial ℂ) (r : Fin (q+4)→I) (l : List (Fin (q+1))) (w : ℂ)
    (H : MvPolynomial (Fin (q+4)) ℂ) :
    trimerRead p (q+1) w
      (chargedQPSecondRowsApply A B C r (l.map (fun i : Fin (q+1)=>i.succ.succ.succ)) H)=
      chargedQPSecondRowsApply A B C (fun i=>r i.succ.succ.succ) l (trimerRead p (q+1) w H) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,chargedQPSecondRowsApply,trimerRead_tail,ih]

private theorem chargedQPTripleCons_one {I : Type*} {q : ℕ}
    (i j k : I) (u : Fin q→I) :
    (Fin.cons i (Fin.cons j (Fin.cons k u : Fin (q+1)→I) : Fin (q+2)→I) : Fin (q+3)→I) (1 : Fin (q+3))=j := by
  change (Fin.cons i (Fin.cons j (Fin.cons k u : Fin (q+1)→I) : Fin (q+2)→I) : Fin (q+3)→I) (Fin.succ (0 : Fin (q+2)))=j
  simp only [Fin.cons_succ,Fin.cons_zero]

private theorem chargedQPTripleCons_two {I : Type*} {q : ℕ}
    (i j k : I) (u : Fin q→I) :
    (Fin.cons i (Fin.cons j (Fin.cons k u : Fin (q+1)→I) : Fin (q+2)→I) : Fin (q+3)→I) (2 : Fin (q+3))=k := by
  change (Fin.cons i (Fin.cons j (Fin.cons k u : Fin (q+1)→I) : Fin (q+2)→I) : Fin (q+3)→I) (Fin.succ (Fin.succ (0 : Fin (q+1))))=k
  simp only [Fin.cons_succ,Fin.cons_zero]

private theorem recurrence (p : ℕ) {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→Polynomial ℂ) (T : (Fin (q+4)→I)→ℂ)
    (l : List (Fin (q+1))) (w : ℂ) (H : MvPolynomial (Fin (q+4)) ℂ) :
    trimerRead p (q+1) w
      (∑ r : Fin (q+4)→I,MvPolynomial.C (T r)*
        chargedQPSecondRowsApply A B C r
          (l.map (fun i : Fin (q+1)=>i.succ.succ.succ)++[0,1,2]) H) =
      ∑ u : Fin (q+1)→I,chargedQPSecondRowsApply A B C u l
        (∑ k : I,∑ j : I,∑ i : I,
          MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*
            trimerRead p (q+1) w
              (chargedSecondRowAt 0 (A i) (B i) (C i)
                (chargedSecondRowAt 1 (A j) (B j) (C j)
                  (chargedSecondRowAt 2 (A k) (B k) (C k) H)))) := by
  classical
  simp only [map_sum,trimerRead_Cmul,
    chargedQPSecondRowsApply_append,rows_tail,
    chargedQPSecondRowsApply]
  rw [chargedQPTripleSuffix_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [chargedQPSecondRowsApply_sum,chargedQPSecondRowsApply_Cmul,
    Fin.cons_zero,Fin.cons_succ,chargedQPTripleCons_one,chargedQPTripleCons_two]

noncomputable def headValue (p : ℕ) {I : Type*} {q : ℕ}
    (A B C : I→Polynomial ℂ) (w : ℂ) (H : MvPolynomial (Fin (q+3)) ℂ)
    (i j k : I) : MvPolynomial (Fin q) ℂ :=
  trimerRead p q w
    (chargedSecondRowAt 0 (A i) (B i) (C i)
        (chargedSecondRowAt 1 (A j) (B j) (C j)
          (chargedSecondRowAt 2 (A k) (B k) (C k) H)))

theorem tripleCube (p : ℕ) {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→Polynomial ℂ) (T : (Fin (q+4)→I)→ℂ)
    (l : List (Fin (q+1))) (w : ℂ) (H : MvPolynomial (Fin (q+4)) ℂ) :
    trimerRead p (q+1) w
      (chargedQPProjectOnList A B C T
        (l.map (fun i : Fin (q+1)=>i.succ.succ.succ)++[0,1,2]) H)=
    chargedQPTripleCube Finset.univ Finset.univ Finset.univ (fun i j k=>
      chargedQPProjectOnList A B C (fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u))))
        l (headValue p A B C w H i j k)) := by
  unfold chargedQPProjectOnList
  rw [recurrence]
  unfold chargedQPTripleCube headValue
  exact (chargedQPProjectOnList_cube_fubini A B C T l Finset.univ Finset.univ Finset.univ
    (headValue p A B C w H)).symm

theorem lowCube (p : ℕ) (hp : 1 ≤ p) {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→Polynomial ℂ) (T : (Fin (q+4)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (l : List (Fin (q+1))) (L : Finset I) (hL : ∀ i∈L,C i=0) (w : ℂ)
    (H : MvPolynomial (Fin (q+4)) ℂ) :
    chargedQPTripleCube L L L (fun i j k=>
      chargedQPProjectOnList A B C (fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u))))
        l (headValue p A B C w ((chargedTripleLocalDelta (q+1))^p*H) i j k))=0 := by
  unfold chargedQPTripleCube
  rw [chargedQPProjectOnList_cube_fubini]
  have hzero (u : Fin (q+1)→I) :
      (∑ k∈L,∑ j∈L,∑ i∈L,MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*
        headValue p A B C w ((chargedTripleLocalDelta (q+1))^p*H) i j k)=0 := by
    have he := noHigh p hp L T hAlt u A B w H
    unfold chargedQPHeadTripleSum at he
    calc
      _ = _ := ?_
      _ = 0 := he
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    simp only [headValue,hL i hi,hL j hj,hL k hk]
  simp only [hzero]
  change (∑ u : Fin (q+1)→I,chargedQPSecondRowsLinear A B C u l 0)=0
  simp only [map_zero,Finset.sum_const_zero]

theorem oneCube (p : ℕ) (hp : 1 ≤ p) {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→Polynomial ℂ) (T : (Fin (q+4)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (l : List (Fin (q+1))) (L U : Finset I) (hL : ∀ i∈L,C i=0)
    (w : ℂ) (W : Polynomial ℂ) :
    let P := chargedQPWeight (q+4) W*(chargedVandermonde : MvPolynomial (Fin (q+4)) ℂ)^p
    let F := fun i j k=>chargedQPProjectOnList A B C
      (fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u)))) l
      (headValue p A B C w P i j k)
    chargedQPTripleCube U L L F+chargedQPTripleCube L U L F+chargedQPTripleCube L L U F=
      MvPolynomial.C (alpha p*(W.eval w)^3)*
      chargedQPProjectOnList A B C (fun u=>chargedQPTrimerContraction L U T u (trimerA p A B) B C w) l
        (chargedQPWeight (q+1) (W*(Polynomial.X-Polynomial.C w)^(3*p))*(chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^p) := by
  classical
  dsimp only
  let P : MvPolynomial (Fin (q+4)) ℂ := chargedQPWeight (q+4) W*chargedVandermonde^p
  let H : MvPolynomial (Fin (q+4)) ℂ := chargedQPWeight (q+4) W*spectator p (q+1)
  let K := headValue p A B C w P
  let F := fun i j k=>chargedQPProjectOnList A B C
      (fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u)))) l (K i j k)
  let T' : (Fin (q+1)→I)→ℂ := fun u=>chargedQPTrimerContraction L U T u (trimerA p A B) B C w
  let Q : MvPolynomial (Fin (q+1)) ℂ :=
    chargedQPWeight (q+1) (W*(Polynomial.X-Polynomial.C w)^(3*p))*chargedVandermonde^p
  change chargedQPTripleCube U L L F+chargedQPTripleCube L U L F+chargedQPTripleCube L L U F=
    MvPolynomial.C (alpha p*(W.eval w)^3)*chargedQPProjectOnList A B C T' l Q
  have hfac : P=(chargedTripleLocalDelta (q+1))^p*H := by
    dsimp only [P,H]
    rw [delta_factor]
    ring
  have hlocal (u : Fin (q+1)→I) :
      chargedQPOneHighTripleSum L U T u K=
        MvPolynomial.C (alpha p*(W.eval w)^3)*(MvPolynomial.C (T' u)*Q) := by
    unfold K
    rw [hfac]
    have hh := oneHigh p hp L U T hAlt u A B C hL w H
    change chargedQPOneHighTripleSum L U T u (headValue p A B C w
      ((chargedTripleLocalDelta (q+1))^p*H)) =
      MvPolynomial.C (alpha p*(W.eval w)^3)*(MvPolynomial.C (T' u)*Q)
    change chargedQPOneHighTripleSum L U T u (headValue p A B C w
      ((chargedTripleLocalDelta (q+1))^p*H))=
      MvPolynomial.C (alpha p*T' u)*chargedTripleSpecialize (q+1) w H at hh
    rw [hh]
    have hW : chargedTripleSpecialize (q+1) w H=MvPolynomial.C ((W.eval w)^3)*Q :=
      trimer_factor p (q+1) W w
    rw [hW]
    simp only [map_mul]
    ring
  have hf :
      chargedQPTripleCube U L L F+chargedQPTripleCube L U L F+chargedQPTripleCube L L U F=
        ∑ u : Fin (q+1)→I,chargedQPSecondRowsApply A B C u l
          (chargedQPOneHighTripleSum L U T u K) := by
    unfold chargedQPTripleCube F
    rw [chargedQPProjectOnList_cube_fubini,chargedQPProjectOnList_cube_fubini,
      chargedQPProjectOnList_cube_fubini]
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [←chargedQPSecondRowsApply_add,←chargedQPSecondRowsApply_add]
    have he := chargedQPOneHighTripleSum_of_cubes L U T hAlt u K
    unfold chargedQPTripleCube at he
    rw [he]
  rw [hf]
  unfold chargedQPProjectOnList
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [hlocal u,chargedQPSecondRowsApply_Cmul,chargedQPSecondRowsApply_Cmul]

end FQHEResearch.PowerQP
