import FQHEResearch.ChargedB02PowerTrimerChain

namespace FQHEResearch.PowerQP
open MvPolynomial

noncomputable def pairA {I : Type*} (s : ℕ) (A B : I → Polynomial ℂ) (i : I) :
    Polynomial ℂ := A i + Polynomial.C (chargedPowerC s-1/2)*(B i).derivative

theorem pairA_eval {I : Type*} (s : ℕ) (A B : I → Polynomial ℂ) (i : I) (w : ℂ) :
    chargedQPPairLowA (pairA s A B i) (B i) w =
      (A i).eval w + chargedPowerC s*(B i).derivative.eval w := by
  simp only [chargedQPPairLowA,pairA,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  ring

theorem pairFactor (s q : ℕ) (W : Polynomial ℂ) (w : ℂ) :
    chargedPairSpecialize q w (chargedQPWeight (q+2) W*chargedPowerPairSpectator s q) =
      C ((W.eval w)^2)*
        (chargedQPWeight q (W*(Polynomial.X-Polynomial.C w)^(2*s))*chargedVandermonde^s) := by
  rw [map_mul,chargedQPWeight_pairSpecialize,chargedPowerPairSpecialize_spectator,
    chargedQPWeight_mul,chargedQPWeight_centerPower]
  ring

theorem pairSum (s : ℕ) (hs : 1 ≤ s) {I : Type*} [Fintype I] {q : ℕ}
    (A B : I→Polynomial ℂ) (T : (Fin (q+2)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (u : Fin q→I) (w : ℂ) (H : MvPolynomial (Fin (q+2)) ℂ) :
    (∑ j : I,∑ i : I,MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*
      chargedPowerPairReduction s q w
        (chargedRowAt 0 (A i) (B i) (chargedRowAt 1 (A j) (B j)
          ((chargedDifference 0 1)^s*H))))=
      MvPolynomial.C (chargedPowerPairScalar s 1*chargedQPPairContraction T (pairA s A B) B w u)*chargedPairSpecialize q w H := by
  classical
  let K : I→I→MvPolynomial (Fin q) ℂ := fun i j=>
    chargedPowerPairReduction s q w
      (chargedRowAt 0 (A i) (B i) (chargedRowAt 1 (A j) (B j) ((chargedDifference 0 1)^s*H)))
  let f : I→ℂ := fun i=>chargedQPPairLowA (pairA s A B i) (B i) w
  let g : I→ℂ := fun i=>(B i).eval w
  let S := chargedPairSpecialize q w H
  change (∑ j : I,∑ i : I,MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*K i j)=
    MvPolynomial.C (chargedPowerPairScalar s 1*chargedContract g (chargedContract f T) u)*S
  have hd (i j : I) : K i j-K j i=MvPolynomial.C (chargedPowerPairScalar s 1*(f i*g j-f j*g i))*S := by
    unfold K
    rw [←map_sub]
    have hne : (0:Fin (q+2)) ≠ 1 := Ne.symm one_ne_zero
    have he := congrArg (chargedPairSpecialize q w)
      (chargedPowerPair_diagonal_extract 0 1 hne s hs (A i) (B i) (A j) (B j) H)
    simp only [chargedPairSpecialize_collapse,map_mul,map_add,map_sub,chargedPairSpecialize_C,
      chargedPairSpecialize_lift_zero] at he
    change chargedPairSpecialize q w (chargedPowerDiff 1 (s-1) _) = _
    rw [he]
    have ha : 2*(s:ℂ)*((A i).eval w*(B j).eval w-(A j).eval w*(B i).eval w)+
        (s:ℂ)*((s:ℂ)-1)*((B i).derivative.eval w*(B j).eval w-
        (B j).derivative.eval w*(B i).eval w) =
        2*(s:ℂ)*(f i*g j-f j*g i) := by
      simp only [f,g,pairA_eval,chargedPowerC]
      ring
    have hb := congrArg (MvPolynomial.C : ℂ →+* MvPolynomial (Fin q) ℂ) ha
    simp only [map_mul,map_add,map_sub] at hb
    rw [hb]
    simp only [chargedPowerPairScalar,mul_one,map_mul,map_sub,S,mul_assoc]
  have h := chargedPairSum_antisym_mv T (chargedTensorAlt_to_head T hAlt) K u
  have hsum := congrArg (MvPolynomial.C : ℂ→+*MvPolynomial (Fin q) ℂ)
    (chargedPowerPairTensor_coefficient T (chargedTensorAlt_to_head T hAlt) (chargedPowerPairScalar s 1) f g u)
  simp only [mul_one,map_sum,map_mul] at hsum
  simp only [hd,←mul_assoc,←Finset.sum_mul] at h
  simp only [map_mul] at h
  rw [hsum] at h
  letI : NoZeroDivisors (MvPolynomial (Fin q) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ q
  apply mul_left_cancel₀ (show (2 : MvPolynomial (Fin q) ℂ)≠0 by
    have h2 : (MvPolynomial.C (2:ℂ) : MvPolynomial (Fin q) ℂ)=2 := by simp only [map_ofNat]
    rw [←h2]
    exact MvPolynomial.C_ne_zero.mpr (by norm_num))
  rw [←h]
  simp only [map_mul,map_ofNat]
  ring

theorem pairStepList (s : ℕ) (hs : 1 ≤ s) {I : Type*} [Fintype I] {q : ℕ}
    (A B : I→Polynomial ℂ) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (l : List (Fin (q+1))) (w : ℂ) (W : Polynomial ℂ) :
    chargedPowerPairReduction s (q+1) w
      (chargedQPProjectOnList A B (fun _=>0) T
        (l.map (fun i : Fin (q+1)=>i.succ.succ)++[0,1])
        (chargedQPWeight (q+3) W*chargedVandermonde^s))=
      MvPolynomial.C (chargedPowerPairScalar s 1*(W.eval w)^2)*
        chargedQPProjectOnList A B (fun _=>0) (chargedQPPairContraction T (pairA s A B) B w) l
          (chargedQPWeight (q+1) (W*(Polynomial.X-Polynomial.C w)^(2*s))*chargedVandermonde^s) := by
  classical
  let H := chargedQPWeight (q+3) W*chargedPowerPairSpectator s (q+1)
  have he : chargedQPWeight (q+3) W*(chargedVandermonde : MvPolynomial (Fin (q+3)) ℂ)^s =
      (chargedDifference (0 : Fin (q+3)) 1)^s*H := by
    rw [chargedVandermonde_power_two_heads]
    dsimp only [H]
    ring
  rw [he]
  unfold chargedQPProjectOnList
  simp only [map_sum,chargedPowerPairReduction_Cmul,chargedQPSecondRowsApply_append,
    chargedPowerPairReduction_rows_tail,chargedQPSecondRowsApply,chargedSecondRowAt_zero_C]
  rw [chargedPairSuffix_sum]
  have hsum :
      (∑ u : Fin (q+1)→I,∑ j : I,∑ i : I,
        (MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*chargedQPSecondRowsApply A B (fun _=>0) u l
          (chargedPowerPairReduction s (q+1) w
            (chargedRowAt 0 (A i) (B i) (chargedRowAt 1 (A j) (B j) ((chargedDifference 0 1)^s*H)))))) =
      ∑ u : Fin (q+1)→I,chargedQPSecondRowsApply A B (fun _=>0) u l
        (∑ j : I,∑ i : I,MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*
          chargedPowerPairReduction s (q+1) w
            (chargedRowAt 0 (A i) (B i) (chargedRowAt 1 (A j) (B j) ((chargedDifference 0 1)^s*H)))) := by
    simp only [chargedQPSecondRowsApply_sum,chargedQPSecondRowsApply_Cmul]
  have hmain :
      (∑ u : Fin (q+1)→I,∑ j : I,∑ i : I,
        (MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*chargedQPSecondRowsApply A B (fun _=>0) u l
          (chargedPowerPairReduction s (q+1) w
            (chargedRowAt 0 (A i) (B i) (chargedRowAt 1 (A j) (B j) ((chargedDifference 0 1)^s*H)))))) =
        MvPolynomial.C (chargedPowerPairScalar s 1*(W.eval w)^2)*
          ∑ u : Fin (q+1)→I,MvPolynomial.C (chargedQPPairContraction T (pairA s A B) B w u)*
            chargedQPSecondRowsApply A B (fun _=>0) u l
              (chargedQPWeight (q+1) (W*(Polynomial.X-Polynomial.C w)^(2*s))*chargedVandermonde^s) := by
    rw [hsum]
    simp_rw [pairSum s hs A B T hAlt]
    have hW : chargedPairSpecialize (q+1) w H =
        MvPolynomial.C ((W.eval w)^2)*
          (chargedQPWeight (q+1) (W*(Polynomial.X-Polynomial.C w)^(2*s))*chargedVandermonde^s) :=
      pairFactor s (q+1) W w
    rw [hW]
    simp only [chargedQPSecondRowsApply_Cmul,map_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [mul_assoc,chargedQPSecondRowsApply_Cmul]
    ring
  simpa only [Fin.cons_zero,Fin.cons_succ] using hmain

/-- Canonical Fin-range order is equivalent to the head-pair-last
operator order by actual commuting physical rows. -/
theorem pairStep (s : ℕ) (hs : 1 ≤ s) {I : Type*} [Fintype I] {q : ℕ}
    (A B : I→Polynomial ℂ) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (w : ℂ) (W : Polynomial ℂ) :
    chargedPowerPairReduction s (q+1) w
      (chargedQPProjectOnList A B (fun _=>0) T (List.finRange (q+3))
        (chargedQPWeight (q+3) W*chargedVandermonde^s))=
      MvPolynomial.C (chargedPowerPairScalar s 1*(W.eval w)^2)*
        chargedQPProjectOnList A B (fun _=>0) (chargedQPPairContraction T (pairA s A B) B w) (List.finRange (q+1))
          (chargedQPWeight (q+1) (W*(Polynomial.X-Polynomial.C w)^(2*s))*chargedVandermonde^s) := by
  have he : List.finRange (q+3)=[0,1]++(List.finRange (q+1)).map (fun i=>i.succ.succ) := by
    rw [List.finRange_succ_eq_map,List.finRange_succ_eq_map,List.map_cons,List.map_map]
    rfl
  have hp : (List.finRange (q+3)).Perm ((List.finRange (q+1)).map (fun i=>i.succ.succ)++[0,1]) := by
    rw [he]
    apply List.perm_append_comm
  rw [chargedQPProjectOnList_perm A B (fun _=>0) T hp]
  exact pairStepList s hs A B T hAlt (List.finRange (q+1)) w W

theorem pairTerminal (s : ℕ) (hs : 1 ≤ s) {I : Type*} [Fintype I]
    (A B : I→Polynomial ℂ) (T : (Fin 2→I)→ℂ) (hAlt : chargedTensorAlt T)
    (w : ℂ) (W : Polynomial ℂ) :
    chargedPowerPairReduction s 0 w
      (chargedQPProjectOnList A B (fun _=>0) T (List.finRange 2)
        (chargedQPWeight 2 W*chargedVandermonde^s))=
      MvPolynomial.C (chargedPowerPairScalar s 1*(W.eval w)^2*chargedQPPairContraction T (pairA s A B) B w Fin.elim0) := by
  classical
  let H := chargedQPWeight 2 W*chargedPowerPairSpectator s 0
  have he : chargedQPWeight 2 W*(chargedVandermonde : MvPolynomial (Fin 2) ℂ)^s =
      (chargedDifference (0 : Fin 2) 1)^s*H := by
    rw [chargedVandermonde_power_two_heads]
    dsimp only [H]
    ring
  rw [he]
  unfold chargedQPProjectOnList
  have hl : List.finRange 2=([0,1] : List (Fin 2)) := by decide
  rw [hl]
  simp only [map_sum,chargedPowerPairReduction_Cmul,chargedQPSecondRowsApply,chargedSecondRowAt_zero_C]
  rw [chargedPairSuffix_sum 0]
  simp only [Fin.cons_zero,Fin.cons_succ]
  change (∑ u : Fin 0→I,∑ j : I,∑ i : I,
    MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*
      chargedPowerPairReduction s 0 w (chargedRowAt 0 (A i) (B i)
        (chargedRowAt 1 (A j) (B j) ((chargedDifference 0 1)^s*H))))=_
  simp_rw [pairSum s hs A B T hAlt]
  let u : Fin 0→I := Fin.elim0
  have hsingle : (Finset.univ : Finset (Fin 0→I))={u} := by
    ext v
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    funext i
    exact Fin.elim0 i
  rw [hsingle,Finset.sum_singleton]
  have hH : chargedPairSpecialize 0 w H=MvPolynomial.C ((W.eval w)^2) := by
    have hh := pairFactor s 0 W w
    have hW0 : chargedQPWeight 0 (W*(Polynomial.X-Polynomial.C w)^(2*s))=1 := by simp [chargedQPWeight]
    have hv0 : (chargedVandermonde : MvPolynomial (Fin 0) ℂ)=1 := by simp [chargedVandermonde]
    simp only [hW0,hv0,one_pow,mul_one] at hh
    exact hh
  rw [hH]
  simp only [map_mul]
  dsimp only [u]
  ring

end FQHEResearch.PowerQP
