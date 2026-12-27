import FQHEResearch.ChargedB02PowerTripleTerminal

namespace FQHEResearch.PowerQP
open MvPolynomial

variable {I : Type*} [Fintype I] {q t h : ℕ}

/-- A suffix of h trimer extractions kills any alternating tensor
supported below h high rows, for an arbitrary spectator. -/
def Deficit (p : ℕ) (A B C : I → Polynomial ℂ) (high : I → Bool) (h : ℕ)
    (l : List (Fin (q+1))) (R : MvPolynomial (Fin (q+1)) ℂ →ₗ[ℂ] MvPolynomial (Fin t) ℂ) : Prop :=
  ∀ (T : (Fin (q+1)→I)→ℂ), chargedTensorAlt T →
    (∀ u, h ≤ chargedQPTupleHighCount high u → T u = 0) →
    ∀ H, R (chargedQPProjectOnList A B C T l (chargedVandermonde^p*H)) = 0

variable {p : ℕ} {A B C : I → Polynomial ℂ} {high : I → Bool}
    {l : List (Fin (q+1))} {R : MvPolynomial (Fin (q+1)) ℂ →ₗ[ℂ] MvPolynomial (Fin t) ℂ}

/-- Both the terminal and nonempty suffixes use this same eight-cube
argument. Multiplicities ≥ 2 cost too many high rows, while multiplicity
zero cancels by alternation. The sharper bound also kills multiplicity one. -/
theorem Deficit.peel (hR : Deficit p A B C high h l R)
    (hp : 1 ≤ p) (hL : ∀ i, high i=false → C i=0)
    (T : (Fin (q+4)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r, h+2 ≤ chargedQPTupleHighCount high r → T r=0)
    (w : ℂ) (H : MvPolynomial (Fin (q+4)) ℂ) :
    let P := chargedVandermonde^p*H
    let L := chargedQPLowLabels I high
    let U := chargedQPHighLabels I high
    let F := fun i j k=>chargedQPProjectOnList A B C
      (fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u)))) l (headValue p A B C w P i j k)
    let Y := R (trimerRead p (q+1) w (chargedQPProjectOnList A B C T
      (l.map (fun i=>i.succ.succ.succ)++[0,1,2]) P))
    Y = R (chargedQPTripleCube U L L F+chargedQPTripleCube L U L F+chargedQPTripleCube L L U F) ∧
      ((∀ r,h+1 ≤ chargedQPTupleHighCount high r → T r=0) → Y = 0) := by
  classical
  intro P L U F Y
  have hl (i : I) (hi : i∈L) : high i=false := (Finset.mem_filter.mp hi).2
  have hh (i : I) (hi : i∈U) : high i=true := (Finset.mem_filter.mp hi).2
  have hlow : chargedQPTripleCube L L L F=0 := by
    unfold F P
    rw [delta_factor,mul_assoc]
    exact lowCube p hp A B C T hAlt l L (fun i hi=>hL i (hl i hi)) w _
  have hbad (d : ℕ) (hd : ∀ r, h+d ≤ chargedQPTupleHighCount high r → T r = 0)
      (L₀ L₁ L₂ : Finset I)
      (hc : ∀ i∈L₀,∀ j∈L₁,∀ k∈L₂,
        d ≤ (if high i then 1 else 0)+(if high j then 1 else 0)+(if high k then 1 else 0)) :
      R (chargedQPTripleCube L₀ L₁ L₂ F)=0 := by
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
      apply hd
      rw [chargedQPTupleHighCount_triple]
      have hv := hc i hi j hj k hk
      omega
    obtain ⟨S,hS⟩ := tail_factor p (q+1) w
      (A i) (B i) (C i) (A j) (B j) (C j) (A k) (B k) (C k) H
    have he : headValue p A B C w P i j k = chargedVandermonde^p*S := hS
    change R (chargedQPProjectOnList A B C T' l (headValue p A B C w P i j k))=0
    rw [he]
    exact hR T' (chargedQPTripleSlice_alt T hAlt i j k) hT' S
  have hb01 (X : Finset I) : R (chargedQPTripleCube U U X F)=0 := by
    apply hbad 2 hT
    intro i hi j hj k hk
    simp only [hh i hi,hh j hj,if_true]
    omega
  have hb02 : R (chargedQPTripleCube U L U F)=0 := by
    apply hbad 2 hT
    intro i hi j hj k hk
    simp only [hh i hi,hh k hk,if_true]
    omega
  have hb12 : R (chargedQPTripleCube L U U F)=0 := by
    apply hbad 2 hT
    intro i hi j hj k hk
    simp only [hh j hj,hh k hk,if_true]
    omega
  have he : Y = R (chargedQPTripleCube U L L F+chargedQPTripleCube L U L F+
      chargedQPTripleCube L L U F) := by
    unfold Y
    rw [tripleCube]
    change R (chargedQPTripleCube Finset.univ Finset.univ Finset.univ F)=_
    rw [chargedQPTripleCube_split high]
    change R (chargedQPTripleCube L L L F+
      chargedQPTripleCube U L L F+chargedQPTripleCube L U L F+chargedQPTripleCube L L U F+
      chargedQPTripleCube U U L F+chargedQPTripleCube U L U F+chargedQPTripleCube L U U F+
      chargedQPTripleCube U U U F)=_
    simp only [map_add,hlow,map_zero,hb01,hb02,hb12,zero_add,add_zero]
  refine ⟨he,?_⟩
  intro hs
  rw [he,map_add,map_add]
  have h0 : R (chargedQPTripleCube U L L F)=0 := by
    apply hbad 1 hs
    intro i hi j hj k hk
    simp only [hh i hi,if_true]
    omega
  have h1 : R (chargedQPTripleCube L U L F)=0 := by
    apply hbad 1 hs
    intro i hi j hj k hk
    simp only [hh j hj,if_true]
    omega
  have h2 : R (chargedQPTripleCube L L U F)=0 := by
    apply hbad 1 hs
    intro i hi j hj k hk
    simp only [hh k hk,if_true]
    omega
  rw [h0,h1,h2,add_zero,add_zero]

theorem Deficit.step (hR : Deficit p A B C high h l R)
    (hp : 1 ≤ p) (hL : ∀ i, high i=false → C i=0) (w : ℂ) :
    Deficit p A B C high (h+1) (l.map (fun i=>i.succ.succ.succ)++[0,1,2])
      (R.comp (trimerRead p (q+1) w)) := by
  intro T hAlt hT H
  exact (hR.peel hp hL T hAlt (fun r hr=>hT r (by omega)) w H).2 hT

theorem Deficit.weighted (hR : Deficit p A B C high h l R)
    (hp : 1 ≤ p) (hL : ∀ i, high i=false → C i=0)
    (T : (Fin (q+4)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r,chargedQPTupleHighCount high r≠h+1→T r=0)
    (w : ℂ) (W : Polynomial ℂ) :
    R (trimerRead p (q+1) w (chargedQPProjectOnList A B C T
      (l.map (fun i=>i.succ.succ.succ)++[0,1,2]) (chargedQPWeight (q+4) W*chargedVandermonde^p))) =
    MvPolynomial.C (alpha p*(W.eval w)^3)*R (chargedQPProjectOnList A B C
      (fun u=>chargedQPTrimerContraction (chargedQPLowLabels I high)
        (chargedQPHighLabels I high) T u (trimerA p A B) B C w) l
      (chargedQPWeight (q+1) (W*(Polynomial.X-Polynomial.C w)^(3*p))*chargedVandermonde^p)) := by
  have he := (hR.peel hp hL T hAlt (fun r hr=>hT r (by omega)) w (chargedQPWeight (q+4) W)).1
  rw [mul_comm _ (chargedQPWeight (q+4) W)] at he
  have hlow (i : I) (hi : i ∈ chargedQPLowLabels I high) : C i = 0 :=
    hL i (Finset.mem_filter.mp hi).2
  rw [he,oneCube p hp A B C T hAlt l _ _ hlow w W]
  simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using
    R.map_smul (alpha p*(W.eval w)^3) (chargedQPProjectOnList A B C
      (fun u=>chargedQPTrimerContraction (chargedQPLowLabels I high)
        (chargedQPHighLabels I high) T u (trimerA p A B) B C w) l
      (chargedQPWeight (q+1) (W*(Polynomial.X-Polynomial.C w)^(3*p))*chargedVandermonde^p))

end FQHEResearch.PowerQP
