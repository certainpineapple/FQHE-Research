import FQHEResearch.ChargedB03Orbitals
import FQHEResearch.ChargedB05Flux
import FQHEResearch.ChargedB03Blocks

/-! Changing an upper orbital by a multiple of an occupied
lower one does not alter the coherent promotion. This will let
us use the pure second-level orbitals in the final representative. -/

namespace FQHEResearch.SingleHole
open JainA05LocalRows Exciton Function
open SingleQP hiding Row

variable {q : ℕ}

theorem alt_shear (D : Fin (q+1) → SingleQP.Row) (i j : Fin (q+1)) (hne : j ≠ i)
    (H : SingleQP.Poly q) (c : ℂ) :
    alt (update D i (D i + c • D j)) H = alt D H := by
  change replaceRow D i H _ = _
  rw [map_add,map_smul,replace_duplicate D H hne,smul_zero,add_zero]
  change alt (update D i (D i)) H = _
  rw [update_eq_self]

theorem coherent_shear (p m : ℕ) (R : Fin (q+1) → Row) {i j : Fin (q+1)}
    (hne : j ≠ i) (k : ℕ) (hj : R j = e k) (c : ℂ) :
    coherent p m (update R i (R i + c • e k)) = coherent p m R := by
  let T := update R i (R i + c • e k)
  have he (a) : promote (p*q) m (T a) = promote (p*q) m (R a) := by
    by_cases ha : a = i
    · subst a
      simp [T,promote,e]
    simp [T,ha]
  unfold coherent
  apply Finset.sum_congr rfl
  intro a _
  change replaceRow (lift ∘ T) a _ (promote _ _ (T a)) = _
  by_cases ha : a = j
  · rw [he,ha,hj,promote_e,map_zero,map_zero]
  change alt (promoted p m T a) _ = alt (promoted p m R a) _
  by_cases hi : a = i
  · subst a
    have h : promoted p m T i = promoted p m R i := by
      funext r
      by_cases hr : r = i
      · subst r
        simp [promoted,he]
      simp [promoted,T,hr]
    rw [h]
  have h : promoted p m T a = update (promoted p m R a) i
      (promoted p m R a i + c • promoted p m R a j) := by
    funext r
    by_cases hr : r = i
    · subst r
      simp [promoted,T,Ne.symm hi,Ne.symm ha,hj,lift]
    simp only [update_of_ne hr,promoted,he]
    by_cases h : r = a
    · subst r; simp
    simp [h,T,hr]
  rw [h,alt_shear _ i j hne]

theorem upper_change (s t : ℂ) (i : ℕ) :
    upper s i = upper t i + ((t-s)*i) • e (i-1) := by
  apply Prod.ext
  · simp [upper,e,Polynomial.derivative_X_pow,Polynomial.smul_eq_C_mul]
    ring
  · simp [upper,e]

end FQHEResearch.SingleHole

/-! In the odd sector all e₀,…,eₘ are occupied before promotion.
Thus the auxiliary and the physical choices of upper orbitals
give exactly the same vector, including its sign. -/

namespace FQHEResearch.SingleHole
open JainA05LocalRows Exciton Function

variable {q m : ℕ} (d : Fin q ≃ Fin m ⊕ Fin (m+2)) (s t : ℂ)

noncomputable def mixed (I : Finset (Fin q)) (i : Fin q) : Row :=
  if i ∈ I then block d s i else block d t i

theorem lower_present (I : Finset (Fin q)) {i : Fin q} {b : Fin (m+2)}
    (hi : d i = .inr b) :
    ∃ j : Fin (q+1), j ≠ i.succ ∧
      head (e m) (mixed d s t I) j = e (b.val-1) := by
  by_cases h : b.val-1 = m
  · exact ⟨0,(Fin.succ_ne_zero i).symm,by rw [head_zero,h]⟩
  let a : Fin m := ⟨b.val-1,by omega⟩
  refine ⟨(d.symm (.inl a)).succ,?_,?_⟩
  · intro he
    have hh := congrArg d (Fin.succ_injective _ he)
    rw [hi,d.apply_symm_apply] at hh
    contradiction
  simp [mixed,block,a]

theorem coherent_mixed (p : ℕ) (I : Finset (Fin q)) :
    coherent p m (head (e m) (mixed d s t I)) =
      coherent p m (head (e m) (block d t)) := by
  induction I using Finset.induction_on with
  | empty => simp [show mixed d s t ∅ = block d t by funext i; simp [mixed]]
  | @insert i I hi ih =>
    have he : mixed d s t (insert i I) = update (mixed d s t I) i (block d s i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [mixed]
      simp [mixed,hj]
    rw [he,← ih]
    cases hd : d i with
    | inl a =>
      have h : block d s i = mixed d s t I i := by simp [mixed,block,hd]
      rw [h,update_eq_self]
    | inr b =>
      obtain ⟨j,hj,he⟩ := lower_present d s t I hd
      have h : block d s i = mixed d s t I i + ((t-s)*b.val) • e (b.val-1) := by
        simpa [mixed,block,hd,hi] using upper_change s t b.val
      rw [h,← update_tail]
      have hh := coherent_shear p m _ hj _ he ((t-s)*b.val)
      rwa [head_succ] at hh

theorem coherent_pure (p : ℕ) :
    coherent p m (head (e m) (block d s)) =
      coherent p m (head (e m) (block d t)) := by
  have h := coherent_mixed d s t p Finset.univ
  rwa [show mixed d s t Finset.univ = block d s by funext i; simp [mixed]] at h

end FQHEResearch.SingleHole
