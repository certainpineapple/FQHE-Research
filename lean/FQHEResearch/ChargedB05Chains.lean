import FQHEResearch.ChargedB05Weight
import FQHEResearch.ChargedB05Reader
import FQHEResearch.ChargedB05Commutator

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Polynomial JainA05LocalOrders
open JainA05RankStability.Exterior (RowGrade)

variable {p D m q u v : ℕ}

noncomputable def second (c : ℂ) (s : ℕ) : Row :=
  (-C c * (X^s : ℂ[X]).derivative,X^s)

noncomputable def ratio (D m : ℕ) : ℂ := (D:ℂ)/(m+2)
noncomputable def auxRatio (D m : ℕ) : ℂ := ((D:ℂ)+1)/(m+1)

theorem promote_second (D m s : ℕ) (c : ℂ) :
    promote D m (second c s) = third D m (X^(s+3)) := by
  simp [promote,second,pow_add,mul_comm]

theorem second_deriv (c : ℂ) (s : ℕ) :
    rowDeriv (second c (s+1)) = ((s+1:ℕ):ℂ) • second c s := by
  apply Prod.ext <;>
    simp only [rowDeriv,second,derivative_X_pow,Nat.succ_sub_one,derivative_mul,
      map_neg,derivative_C,neg_zero,zero_mul,zero_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_C_mul]
  ring

theorem e_deriv (s : ℕ) : rowDeriv (e (s+1)) = ((s+1:ℕ):ℂ) • e s := by
  simp [rowDeriv,e,derivative_X_pow,smul_eq_C_mul]

theorem grade_second (c : ℂ) (s : ℕ) : RowGrade (second c s) s := by
  refine ⟨?_,?_⟩
  · intro i hi
    by_contra h
    change (-C c * (X^s : ℂ[X]).derivative).coeff i ≠ 0 at hi
    rw [neg_mul,coeff_neg,coeff_C_mul,coeff_derivative,coeff_X_pow,if_neg h] at hi
    simp at hi
  · simp [second,coeff_X_pow]

theorem e_auxiliary (D : ℕ) {s : ℕ} (hs : s < m) : InK D m (e s) := by
  refine ⟨fun j hj=>?_,fun _ _=>by simp [e],?_⟩
  · simp [e,coeff_X_pow,show j≠s by omega]
  · simp [e,coeff_X_pow,show m≠s by omega]

theorem second_auxiliary (D : ℕ) {s : ℕ} (hs : s ≤ m+1) :
    InK D m (second (auxRatio D m) s) := by
  have h := grade_second (auxRatio D m) s
  refine ⟨fun i hi=>by by_contra hn; have := h.1 i hn; omega,
    fun i hi=>by by_contra hn; have := h.2 i hn; omega,?_⟩
  simp only [second,neg_mul,coeff_neg,coeff_C_mul,coeff_derivative,coeff_X_pow]
  split
  · have hn : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    unfold auxRatio
    field_simp
  · simp

/-- The two chains of C.2. We allow arbitrary lengths below the
top edges. The branch choices later omit precisely one final row. -/
noncomputable def chain (c : ℂ) (t : Fin u ⊕ Fin v) : Row :=
  Sum.elim (fun i=>e i.val) (fun j=>second c j.val) t

def grade (t : Fin u ⊕ Fin v) : ℕ := Sum.elim (fun i=>i.val+1) (fun j=>j.val) t

theorem chain_grade (c : ℂ) (t : Fin u ⊕ Fin v) : RowGrade (chain c t) (grade t) := by
  cases t with
  | inl i => exact grade_e _
  | inr j => exact grade_second _ _

theorem chain_mem (D : ℕ) (hu : u ≤ m) (hv : v ≤ m+2) (t : Fin u ⊕ Fin v) :
    InK D m (chain (auxRatio D m) t) := by
  cases t with
  | inl i => exact e_auxiliary D (s:=i.val) (by omega)
  | inr j => exact second_auxiliary D (s:=j.val) (by omega)

noncomputable def dualRow (c : ℂ) (t : Fin u ⊕ Fin v) : Row →ₗ[ℂ] ℂ :=
  Sum.elim (fun i : Fin u=>Atest i.val + (c*((i.val+1:ℕ):ℂ)) • Btest (i.val+1))
    (fun j : Fin v=>Btest j.val) t

theorem dual_chain (c : ℂ) (i j : Fin u ⊕ Fin v) :
    dualRow c j (chain c i) = if i=j then 1 else 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp [dualRow,chain,e,Atest_apply,Btest_apply,coeff_X_pow,Fin.val_inj,eq_comm]
    | inr j =>
      simp [dualRow,chain,e,Btest_apply]
  | inr i =>
    cases j with
    | inl j =>
      simp only [dualRow,chain,Sum.elim_inl,Sum.elim_inr,LinearMap.add_apply,
        LinearMap.smul_apply,Atest_apply,Btest_apply,second,neg_mul,coeff_neg,
        coeff_C_mul,coeff_derivative,Sum.inr_ne_inl,if_false,smul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
    | inr j =>
      simp [dualRow,chain,second,Btest_apply,coeff_X_pow,Fin.val_inj,eq_comm]

theorem chain_nonzero (hp : 1 ≤ p) (hm : m+5 ≤ q+1)
    (hu : u ≤ m) (hv : v ≤ m+2) (σ : Fin q ≃ Fin u ⊕ Fin v) :
    theta p m (chain (auxRatio (p*q) m) ∘ σ) ∉ ordinary p m q := by
  let c := auxRatio (p*q) m
  obtain ⟨L,hL,h⟩ := read_theta hp hm (dualRow c ∘ σ)
  let T := chain c ∘ σ
  have ht : ∀ i, InK (p*q) m (T i) := fun i=>chain_mem _ hu hv (σ i)
  have he := h T ht
  have hd : (Matrix.of fun i j => (dualRow c ∘ σ) j (T i)) = (1 : Matrix (Fin q) (Fin q) ℂ) := by
    ext i j
    simp [T,dual_chain,Matrix.one_apply]
  rw [hd,Matrix.det_one] at he
  intro hn
  have hz : L (theta p m T) = 0 := hL hn
  exact one_ne_zero (he.symm.trans hz)

end FQHEResearch.Exciton
