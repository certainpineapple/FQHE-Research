import FQHEResearch.ChargedBlockMatrix
import FQHEResearch.ChargedTensorSliceDivision
import FQHEResearch.ChargedTensorTransform

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedSlotPolynomial_eq_coeff {a q : ℕ}
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ) (b : Fin 2)
    (u : Fin q→Fin 2 × Fin a) :
    chargedSlotPolynomial T b u =
      chargedCoefficientPolynomial (fun j : Fin a=>T (Fin.cons (b,j) u)) := by
  classical
  simp only [chargedSlotPolynomial, chargedCoefficientPolynomial, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' hb' hne
    simp [hne]
  · simp

theorem chargedHead_in_W_range {a q : ℕ} (S : Finset ℂ) (ha : S.card<a)
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ)
    (hKer : ∀ w∈S, ∀ b : Fin 2,
      chargedContract (chargedEvalCovector b w) T=0)
    (u : Fin q→Fin 2 × Fin a) :
    ∃ x : Fin 2 × Fin (a-S.card)→ℂ,
      (fun i=>T (Fin.cons i u))=
      chargedMatrixApply (chargedBlockMatrix (chargedMultiplyMatrix (chargedCenterProduct S))) x := by
  classical
  have h (b : Fin 2) : ∃ Q : ℂ[X],
      chargedSlotPolynomial T b u=chargedCenterProduct S*Q ∧
      Q.natDegree<a-S.card := by
    apply chargedCenterProduct_division_bound S _ a
    · intro w hw
      rw [chargedSlotPolynomial_eval,hKer w hw b]
      rfl
    · exact chargedSlotPolynomial_natDegree (by omega) T b u
    · exact ha
  choose Q hQ hdeg using h
  let x : Fin 2 × Fin (a-S.card)→ℂ := fun i=> (Q i.1).coeff i.2.val
  refine ⟨x,?_⟩
  funext i
  rw [chargedBlockMatrix_apply]
  change T (Fin.cons i u)=
    ∑ j : Fin (a-S.card), (chargedMultiplyMatrix (chargedCenterProduct S) i.2 j*(Q i.1).coeff j.val)
  rw [chargedMultiplyMatrix_coeff,
    chargedCoefficientPolynomial_reconstruct (Q i.1) (hdeg i.1), ←hQ i.1,
    chargedSlotPolynomial_eq_coeff, chargedCoefficientPolynomial_coeff]

theorem chargedSlice_preserves_kernel {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+2)→I)→ℂ) (hAlt : chargedTensorAlt T) (f : I→ℂ)
    (hKer : chargedContract f T=0) (a : I) :
    chargedContract f (fun v=>T (Fin.cons a v))=0 := by
  classical
  funext u
  have h := congrFun hKer (Fin.cons a u)
  change (∑ j, (f j*T (Fin.cons j (Fin.cons a u))))=0 at h
  change (∑ j, (f j*T (Fin.cons a (Fin.cons j u))))=0
  calc
    (∑ j, (f j*T (Fin.cons a (Fin.cons j u)))) =
      -(∑ j, (f j*T (Fin.cons j (Fin.cons a u)))) := by
        rw [←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [chargedTensorAlt_to_head T hAlt a j u]
        ring
    _=0 := by rw [h,neg_zero]

theorem chargedW_head_fixed {a q : ℕ} (S : Finset ℂ) (ha : S.card<a)
    (N : Fin (a-S.card)→Fin a→ℂ)
    (hN : ∀ x : Fin (a-S.card)→ℂ, chargedMatrixApply N
      (chargedMatrixApply (chargedMultiplyMatrix (chargedCenterProduct S)) x)=x)
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ)
    (hKer : ∀ w∈S, ∀ b : Fin 2,
      chargedContract (chargedEvalCovector b w) T=0)
    (i : Fin 2 × Fin a) (u : Fin q→Fin 2 × Fin a) :
    (∑ k : Fin 2 × Fin a,
        ((∑ j : Fin 2 × Fin (a-S.card),
          (chargedBlockMatrix (chargedMultiplyMatrix (chargedCenterProduct S)) i j*
            chargedBlockMatrix N j k))*T (Fin.cons k u))) = T (Fin.cons i u) := by
  classical
  let M : (Fin 2 × Fin a)→(Fin 2 × Fin (a-S.card))→ℂ :=
    chargedBlockMatrix (chargedMultiplyMatrix (chargedCenterProduct S))
  let Nb := chargedBlockMatrix N
  let L : (Fin 2 × Fin a)→(Fin 2 × Fin a)→ℂ := fun i k=>∑ j, (M i j*Nb j k)
  obtain ⟨x,hx⟩ := chargedHead_in_W_range S ha T hKer u
  have hf : chargedMatrixApply L (fun j=>T (Fin.cons j u)) =
      fun j=>T (Fin.cons j u) := by
    dsimp [L]
    rw [chargedMatrixApply_comp,hx]
    change chargedMatrixApply M (chargedMatrixApply (chargedBlockMatrix N)
      (chargedMatrixApply M x)) = chargedMatrixApply M x
    rw [chargedBlockMatrix_left_inverse _ N hN]
  exact congrFun hf i

theorem chargedW_fixedSlices {a : ℕ} (S : Finset ℂ) (ha : S.card<a)
    (N : Fin (a-S.card)→Fin a→ℂ)
    (hN : ∀ x : Fin (a-S.card)→ℂ, chargedMatrixApply N
      (chargedMatrixApply (chargedMultiplyMatrix (chargedCenterProduct S)) x)=x)
    (q : ℕ) (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ)
    (hAlt : chargedTensorAlt T)
    (hKer : ∀ w∈S, ∀ b : Fin 2,
      chargedContract (chargedEvalCovector b w) T=0) :
    chargedTensorFixedSlices
      (fun i k=>∑ j : Fin 2 × Fin (a-S.card),
        (chargedBlockMatrix (chargedMultiplyMatrix (chargedCenterProduct S)) i j*
          chargedBlockMatrix N j k)) (q+1) T := by
  classical
  induction q with
  | zero =>
    exact ⟨chargedW_head_fixed S ha N hN T hKer,fun _=>trivial⟩
  | succ q ih =>
    refine ⟨chargedW_head_fixed S ha N hN T hKer,?_⟩
    intro a'
    exact ih (fun v=>T (Fin.cons a' v)) (chargedTensorAlt_slice T hAlt a')
      (fun w hw b=>chargedSlice_preserves_kernel T hAlt _ (hKer w hw b) a')

theorem chargedJoint_W_quotient {a : ℕ} (S : Finset ℂ) (ha : S.card<a)
    (q : ℕ) (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ)
    (hAlt : chargedTensorAlt T)
    (hKer : ∀ w∈S, ∀ b : Fin 2,
      chargedContract (chargedEvalCovector b w) T=0) :
    ∃ Q : (Fin (q+1)→Fin 2 × Fin (a-S.card))→ℂ,
      chargedTensorTransform
        (chargedBlockMatrix (chargedMultiplyMatrix (chargedCenterProduct S))) (q+1) Q=T := by
  have hd : 0<a-S.card := by omega
  have hdeg : (chargedCenterProduct S).natDegree+(a-S.card)≤a := by
    rw [chargedCenterProduct_natDegree]
    omega
  obtain ⟨N,hN⟩ := chargedMultiplyMatrix_left_inverse (chargedCenterProduct S)
    (chargedCenterProduct_ne_zero S) hd hdeg
  exact chargedTensorTransform_reconstruct
    (chargedBlockMatrix (chargedMultiplyMatrix (chargedCenterProduct S)))
    (chargedBlockMatrix N) (q+1) T
    (chargedW_fixedSlices S ha N hN q T hAlt hKer)

end FQHEResearch
