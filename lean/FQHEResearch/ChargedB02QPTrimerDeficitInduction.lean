import FQHEResearch.ChargedB02QPProjectCubeRecurrence

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Actual ordered list of all physical electrons, with h head
trimers followed by n+1 remaining electrons. -/
def chargedQPTrimerList (n : ℕ) : (h : ℕ)→List (Fin (n+3*h+1))
  | 0=>List.finRange (n+1)
  | h+1=>(chargedQPTrimerList n h).map (fun i=>i.succ.succ.succ)++[0,1,2]

/-- Actual successive common-center trimer extraction, as a linear map. -/
noncomputable def chargedQPTrimerReadout (n : ℕ) :
    (h : ℕ)→(Fin h→ℂ)→
      (MvPolynomial (Fin (n+3*h+1)) ℂ→ₗ[ℂ]MvPolynomial (Fin (n+1)) ℂ)
  | 0,_=>LinearMap.id
  | h+1,z=>(chargedQPTrimerReadout n h (Fin.tail z)).comp
    (chargedQPTripleExtractLinear (n+3*h+1) (z 0))

/-- Crucial exact global high-count deficit theorem. An arbitrary
alternating coefficient tensor with fewer than h high rows in every
nonzero assignment has zero extraction on h prescribed trimers. The
input is full Δ² times an ARBITRARY spectator polynomial. Neither
product W nor any one-high assumption is needed; multi-high prefixes
leave the full tail Δ² factor and the same induction applies. -/
theorem chargedQPTrimerReadout_deficient {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (n h : ℕ) (z : Fin h→ℂ)
    (T : (Fin (n+3*h+1)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r,h≤chargedQPTupleHighCount high r→T r=0)
    (H : MvPolynomial (Fin (n+3*h+1)) ℂ) :
    chargedQPTrimerReadout n h z
      (chargedQPProjectOnList A B C T (chargedQPTrimerList n h)
        ((chargedVandermonde : MvPolynomial (Fin (n+3*h+1)) ℂ)^2*H))=0 := by
  classical
  induction h with
  | zero =>
    have hz : T=0 := by
      funext r
      exact hT r (Nat.zero_le _)
    rw [hz,chargedQPProjectOnList_zeroTensor,map_zero]
  | succ h ih =>
    let q := n+3*h
    let l := chargedQPTrimerList n h
    let H0 : MvPolynomial (Fin (q+4)) ℂ := H
    let P : MvPolynomial (Fin (q+4)) ℂ := (chargedVandermonde : MvPolynomial (Fin (q+4)) ℂ)^2*H0
    let L := chargedQPLowLabels I high
    let U := chargedQPHighLabels I high
    let F : I→I→I→MvPolynomial (Fin (q+1)) ℂ := fun i j k=>
      chargedQPProjectOnList A B C (fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u))))
        l (chargedQPTripleHeadValue A B C (z 0) P i j k)
    have hlowmem (i : I) (hi : i∈L) : high i=false := by
      change i∈Finset.univ.filter (fun j : I=>high j=false) at hi
      exact (Finset.mem_filter.mp hi).2
    have hhighmem (i : I) (hi : i∈U) : high i=true := by
      change i∈Finset.univ.filter (fun j : I=>high j=true) at hi
      exact (Finset.mem_filter.mp hi).2
    have hlow : chargedQPTripleCube L L L F=0 := by
      let S : MvPolynomial (Fin (q+4)) ℂ := chargedTripleSpectatorFactor (q+1)*H0
      have hp : P=(chargedTripleLocalDelta (q+1))^2*S := by
        dsimp only [P,S]
        rw [chargedVandermonde_sq_three_heads]
        ring
      unfold F
      rw [hp]
      exact chargedQPProjectOnList_lowCube_zero A B C T hAlt l L
        (fun i hi=>hL i (hlowmem i hi)) (z 0) S
    have hbad (L₀ L₁ L₂ : Finset I)
        (hc : ∀ i∈L₀,∀ j∈L₁,∀ k∈L₂,
          1≤(if high i then 1 else 0)+(if high j then 1 else 0)+(if high k then 1 else 0)) :
        chargedQPTrimerReadout n h (Fin.tail z) (chargedQPTripleCube L₀ L₁ L₂ F)=0 := by
      simp only [chargedQPTripleCube,map_sum]
      apply Finset.sum_eq_zero
      intro k hk
      apply Finset.sum_eq_zero
      intro j hj
      apply Finset.sum_eq_zero
      intro i hi
      let T' : (Fin (q+1)→I)→ℂ := fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u)))
      have hT' : ∀ u,h≤chargedQPTupleHighCount high u→T' u=0 := by
        intro u hu
        apply hT
        rw [chargedQPTupleHighCount_triple]
        have hh := hc i hi j hj k hk
        omega
      have ha' : chargedTensorAlt T' := chargedQPTripleSlice_alt T hAlt i j k
      obtain ⟨R,hR⟩ := chargedQPTripleRows_deltaSq_tail (q+1) (z 0)
        (Fin.cons (A i) (Fin.cons (A j) (Fin.cons (A k) Fin.elim0)))
        (Fin.cons (B i) (Fin.cons (B j) (Fin.cons (B k) Fin.elim0)))
        (Fin.cons (C i) (Fin.cons (C j) (Fin.cons (C k) Fin.elim0))) H0
      have he : chargedQPTripleHeadValue A B C (z 0) P i j k=
          (chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2*R := by
        exact hR
      change chargedQPTrimerReadout n h (Fin.tail z)
        (chargedQPProjectOnList A B C T' l (chargedQPTripleHeadValue A B C (z 0) P i j k))=0
      rw [he]
      exact ih (Fin.tail z) T' ha' hT' R
    have hb0 (X Y : Finset I) :
        chargedQPTrimerReadout n h (Fin.tail z) (chargedQPTripleCube U X Y F)=0 := by
      apply hbad
      intro i hi j hj k hk
      have hh := hhighmem i hi
      simp only [hh,if_true]
      omega
    have hb1 (X Y : Finset I) :
        chargedQPTrimerReadout n h (Fin.tail z) (chargedQPTripleCube X U Y F)=0 := by
      apply hbad
      intro i hi j hj k hk
      have hh := hhighmem j hj
      simp only [hh,if_true]
      omega
    have hb2 (X Y : Finset I) :
        chargedQPTrimerReadout n h (Fin.tail z) (chargedQPTripleCube X Y U F)=0 := by
      apply hbad
      intro i hi j hj k hk
      have hh := hhighmem k hk
      simp only [hh,if_true]
      omega
    change chargedQPTrimerReadout n h (Fin.tail z)
      (chargedTripleExtract (q+1) (z 0)
        (chargedQPProjectOnList A B C T
          (l.map (fun i : Fin (q+1)=>i.succ.succ.succ)++[0,1,2]) P))=0
    rw [chargedQPProjectOnList_triple]
    change chargedQPTrimerReadout n h (Fin.tail z)
      (chargedQPTripleCube Finset.univ Finset.univ Finset.univ F)=0
    rw [chargedQPTripleCube_split high]
    change chargedQPTrimerReadout n h (Fin.tail z)
      (chargedQPTripleCube L L L F+
       chargedQPTripleCube U L L F+chargedQPTripleCube L U L F+
       chargedQPTripleCube L L U F+chargedQPTripleCube U U L F+
       chargedQPTripleCube U L U F+chargedQPTripleCube L U U F+
       chargedQPTripleCube U U U F)=0
    simp only [map_add,hlow,map_zero,hb0,hb1,hb2,add_zero]

end FQHEResearch
