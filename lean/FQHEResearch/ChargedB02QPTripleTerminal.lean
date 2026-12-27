import FQHEResearch.ChargedB02QPWedgeMaskedCovectors

namespace FQHEResearch
open Polynomial
open scoped BigOperators

private theorem chargedQPTripleTerminal_cons_one {I : Type*} (i j k : I) (u : Fin 0→I) :
    (Fin.cons i (Fin.cons j (Fin.cons k u : Fin 1→I) : Fin 2→I) : Fin 3→I) 1=j := by
  change (Fin.cons i (Fin.cons j (Fin.cons k u : Fin 1→I) : Fin 2→I) : Fin 3→I)
    (Fin.succ (0 : Fin 2))=j
  simp only [Fin.cons_succ,Fin.cons_zero]

private theorem chargedQPTripleTerminal_cons_two {I : Type*} (i j k : I) (u : Fin 0→I) :
    (Fin.cons i (Fin.cons j (Fin.cons k u : Fin 1→I) : Fin 2→I) : Fin 3→I) 2=k := by
  change (Fin.cons i (Fin.cons j (Fin.cons k u : Fin 1→I) : Fin 2→I) : Fin 3→I)
    (Fin.succ (Fin.succ (0 : Fin 1)))=k
  simp only [Fin.cons_succ,Fin.cons_zero]

/-- Exact physical final three-electron extraction is the full head
cube with empty suffix. No high-row count assumption here. -/
theorem chargedQPTripleTerminal_cube {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (T : (Fin 3→I)→ℂ) (w : ℂ) (P : MvPolynomial (Fin 3) ℂ) :
    chargedTripleExtract 0 w
      (chargedQPProjectOnList A B C T (List.finRange 3) P)=
    chargedQPTripleCube Finset.univ Finset.univ Finset.univ (fun i j k=>
      MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k (Fin.elim0 : Fin 0→I)))))*
      chargedQPTripleHeadValue A B C w P i j k) := by
  classical
  unfold chargedQPProjectOnList
  have hl : List.finRange 3=([0,1,2] : List (Fin 3)) := by decide
  rw [hl]
  simp only [chargedQPTripleExtract_sum,chargedQPTripleExtract_Cmul,chargedQPSecondRowsApply]
  rw [chargedQPTripleSuffix_sum 0]
  let u : Fin 0→I := Fin.elim0
  have hsingle : (Finset.univ : Finset (Fin 0→I))={u} := by
    ext v
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    funext i
    exact Fin.elim0 i
  rw [hsingle,Finset.sum_singleton]
  simp only [Fin.cons_zero,chargedQPTripleTerminal_cons_one,chargedQPTripleTerminal_cons_two,
    chargedQPTripleCube,chargedQPTripleHeadValue,u]

/-- The final trimer formula for an arbitrary spectator H times full
Δ³², with at most one high label in every nonzero tensor coefficient.
The zero-high block cancels and the one-high block is the exact
physical scalar. This encompasses both terminal exact and deficit. -/
theorem chargedQPTripleTerminal_atMostOne {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (T : (Fin 3→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r,2≤chargedQPTupleHighCount high r→T r=0)
    (w : ℂ) (H : MvPolynomial (Fin 3) ℂ) :
    chargedTripleExtract 0 w
      (chargedQPProjectOnList A B C T (List.finRange 3)
        (chargedVandermonde^2*H))=
      MvPolynomial.C (132*chargedQPTrimerContraction (chargedQPLowLabels I high)
        (chargedQPHighLabels I high) T Fin.elim0 A B C w)*
      chargedTripleSpecialize 0 w (chargedTripleSpectatorFactor 0*H) := by
  classical
  let L := chargedQPLowLabels I high
  let U := chargedQPHighLabels I high
  let S := chargedTripleSpectatorFactor 0*H
  let u : Fin 0→I := Fin.elim0
  let P : MvPolynomial (Fin 3) ℂ := chargedVandermonde^2*H
  let K := chargedQPTripleHeadValue A B C w P
  let G : I→I→I→MvPolynomial (Fin 0) ℂ := fun i j k=>
    MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*K i j k
  have hp : P=(chargedTripleLocalDelta 0)^2*S := by
    dsimp only [P,S]
    rw [chargedVandermonde_sq_three_heads]
    ring
  have hl (i : I) (hi : i∈L) : high i=false := by
    change i∈Finset.univ.filter (fun j : I=>high j=false) at hi
    exact (Finset.mem_filter.mp hi).2
  have hh (i : I) (hi : i∈U) : high i=true := by
    change i∈Finset.univ.filter (fun j : I=>high j=true) at hi
    exact (Finset.mem_filter.mp hi).2
  have hzero : chargedQPTripleCube L L L G=0 := by
    have he := chargedQPHeadTripleSum_noHigh L T hAlt u A B w S
    unfold chargedQPHeadTripleSum at he
    calc
      _ = _ := ?_
      _ = 0 := he
    unfold chargedQPTripleCube
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    simp only [G,K,hp,chargedQPTripleHeadValue,hL i (hl i hi),hL j (hl j hj),hL k (hl k hk)]
  have hbad (L₀ L₁ L₂ : Finset I)
      (hc : ∀ i∈L₀,∀ j∈L₁,∀ k∈L₂,
        2≤(if high i then 1 else 0)+(if high j then 1 else 0)+(if high k then 1 else 0)) :
      chargedQPTripleCube L₀ L₁ L₂ G=0 := by
    unfold chargedQPTripleCube
    apply Finset.sum_eq_zero
    intro k hk
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro i hi
    have ht : T (Fin.cons i (Fin.cons j (Fin.cons k u)))=0 := by
      apply hT
      rw [chargedQPTupleHighCount_triple]
      have hv := hc i hi j hj k hk
      omega
    simp only [G,ht,map_zero,zero_mul]
  have hb01 (X : Finset I) : chargedQPTripleCube U U X G=0 := by
    apply hbad
    intro i hi j hj k hk
    simp only [hh i hi,hh j hj,if_true]
    omega
  have hb02 (X : Finset I) : chargedQPTripleCube U X U G=0 := by
    apply hbad
    intro i hi j hj k hk
    simp only [hh i hi,hh k hk,if_true]
    omega
  have hb12 (X : Finset I) : chargedQPTripleCube X U U G=0 := by
    apply hbad
    intro i hi j hj k hk
    simp only [hh j hj,hh k hk,if_true]
    omega
  rw [chargedQPTripleTerminal_cube]
  change chargedQPTripleCube Finset.univ Finset.univ Finset.univ G=_
  rw [chargedQPTripleCube_split high]
  change chargedQPTripleCube L L L G+chargedQPTripleCube U L L G+
    chargedQPTripleCube L U L G+chargedQPTripleCube L L U G+
    chargedQPTripleCube U U L G+chargedQPTripleCube U L U G+
    chargedQPTripleCube L U U G+chargedQPTripleCube U U U G=_
  simp only [hzero,hb01,hb02,hb12,zero_add,add_zero]
  have he := chargedQPOneHighTripleSum_of_cubes L U T hAlt u K
  change chargedQPTripleCube U L L G+chargedQPTripleCube L U L G+chargedQPTripleCube L L U G=_ at he
  rw [he]
  unfold K
  rw [hp]
  exact chargedQPOneHighTrimer_physical L U T hAlt u A B C (fun i hi=>hL i (hl i hi)) w S

/-- Final trimer with no high label: exact arbitrary-spectator zero. -/
theorem chargedQPTripleTerminal_deficient {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (T : (Fin 3→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r,1≤chargedQPTupleHighCount high r→T r=0)
    (w : ℂ) (H : MvPolynomial (Fin 3) ℂ) :
    chargedTripleExtract 0 w
      (chargedQPProjectOnList A B C T (List.finRange 3) (chargedVandermonde^2*H))=0 := by
  classical
  rw [chargedQPTripleTerminal_atMostOne A B C high hL T hAlt (fun r hr=>hT r (by omega)) w H]
  have hz : chargedQPTrimerContraction (chargedQPLowLabels I high)
        (chargedQPHighLabels I high) T Fin.elim0 A B C w=0 := by
    unfold chargedQPTrimerContraction
    apply Finset.sum_eq_zero
    intro k hk
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro i hi
    have hk' : high k=true := (Finset.mem_filter.mp hk).2
    have he : T (Fin.cons i (Fin.cons j (Fin.cons k (Fin.elim0 : Fin 0→I))))=0 := by
      apply hT
      rw [chargedQPTupleHighCount_triple]
      simp only [hk',if_true]
      omega
    simp only [he,zero_mul]
  simp only [hz,mul_zero,map_zero,zero_mul]

/-- Final weighted actual three-electron extraction with exactly one
high row, retaining exact mixed W scalar at zero remaining electrons. -/
theorem chargedQPTripleTerminal_weighted {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (T : (Fin 3→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r,chargedQPTupleHighCount high r≠1→T r=0)
    (w : ℂ) (W : ℂ[X]) :
    chargedTripleExtract 0 w
      (chargedQPProjectOnList A B C T (List.finRange 3)
        (chargedQPWeight 3 W*chargedVandermonde^2))=
      MvPolynomial.C (132*(W.eval w)^3*chargedQPTrimerContraction (chargedQPLowLabels I high)
        (chargedQPHighLabels I high) T Fin.elim0 A B C w) := by
  have he : chargedQPWeight 3 W*(chargedVandermonde : MvPolynomial (Fin 3) ℂ)^2 =
       chargedVandermonde^2*chargedQPWeight 3 W := by ring
  rw [he,chargedQPTripleTerminal_atMostOne A B C high hL T hAlt
    (fun r hr=>hT r (by omega))]
  rw [mul_comm (chargedTripleSpectatorFactor 0)]
  have hW := chargedQPWeight_tripleFactor 0 W w
  have h0 : (chargedVandermonde : MvPolynomial (Fin 0) ℂ)=1 := by simp [chargedVandermonde]
  have hW0 : chargedQPWeight 0 (W*(X-Polynomial.C w)^6)=1 := by simp [chargedQPWeight]
  simp only [hW0,h0,one_pow,mul_one] at hW
  rw [hW]
  simp only [map_mul]
  ring

end FQHEResearch
