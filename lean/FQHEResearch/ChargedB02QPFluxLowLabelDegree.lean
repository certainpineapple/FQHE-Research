import FQHEResearch.ChargedB02QPFluxQuadraticDegree

namespace FQHEResearch
open Polynomial

/-- Actual lower Eq6 basis, not a bound on an arbitrary A/B pair.
The last row exactly cancels the top degree when the Jastrow exponent
is P. -/
theorem chargedQPEq6LowRow_degree (m P k : ℕ) (hk : k≤P)
    (r : Fin (m+2)⊕Fin (m+2)) :
    (chargedQPEq6LowA (m+1) (P:ℂ) r*X^k+
      chargedQPEq6LowB (m+1) r*(X^k).derivative).natDegree≤P+m := by
  cases r with
  | inl i =>
    simp only [chargedQPEq6LowA,chargedQPEq6LowB,zero_mul,zero_add]
    cases k with
    | zero => simp
    | succ k =>
      rw [derivative_X_pow,show k+1-1=k by omega]
      rw [show X^i.val*(C ((k+1:ℕ):ℂ)*X^k)=
        C ((k+1:ℕ):ℂ)*X^(i.val+k) by rw [pow_add]; ring]
      apply le_trans (natDegree_C_mul_le _ _)
      rw [natDegree_X_pow]
      have hi := i.isLt
      omega
  | inr i =>
    by_cases hi : i=Fin.last (m+1)
    · subst i
      simp only [chargedQPEq6LowA,chargedQPEq6LowB,if_pos rfl,if_true]
      have he : -C (P:ℂ)*X^(m+1)*X^k+
        X^(m+1+1)*(X^k).derivative=C ((k:ℂ)-(P:ℂ))*X^(m+1+k) := by
        cases k with
        | zero => simp [map_neg]
        | succ k =>
          rw [derivative_X_pow,show k+1-1=k by omega]
          simp only [map_sub,pow_add]
          ring
      rw [he]
      by_cases h : k=P
      · subst k; simp
      · apply le_trans (natDegree_C_mul_le _ _)
        rw [natDegree_X_pow]
        omega
    · simp only [chargedQPEq6LowA,chargedQPEq6LowB,if_neg hi,zero_mul,add_zero]
      rw [←pow_add,natDegree_X_pow]
      have hlt : i.val<m+1 := by
        have h := i.isLt
        have hne : i.val ≠ m+1 := by
          intro he
          apply hi
          apply Fin.ext
          change i.val=m+1
          exact he
        omega
      omega

theorem chargedQPEq6ByCountRow_degree (c m P k : ℕ) (hc : c=m+2) (hk : k≤P)
    (r : Fin c⊕Fin c) :
    (chargedQPEq6AByCount (P:ℂ) c r*X^k+
      chargedQPEq6BByCount c r*(X^k).derivative).natDegree≤P+m := by
  subst c
  exact chargedQPEq6LowRow_degree m P k hk r

/-- Every actual occupied row with the original physical coefficient
bounds maps each Jastrow monomial of exponent at most P_s to flux
P_s+m. Lower rows use the exact Eq6 boundary term, high rows use
the actual quadratic homogeneous projection. -/
theorem chargedQPLabelRow_degree (n d k : ℕ) (hd : 1≤d) (hn : 3*d≤n)
    (hk : k≤2*(2*n-1))
    (F0 F1 F2 : Fin (n+3-d)→ℂ[X])
    (hF : ∀ i, chargedCoeffBound ((n-2-d)+3) (F0 i) ∧
      chargedCoeffBound ((n-2-d)+3) (F1 i) ∧ chargedCoeffBound ((n-2-d)+3) (F2 i))
    (hC : ∀ i,chargedB02HighestC (F0 i) (F1 i) (F2 i)=X^i.val)
    (r : ChargedQPLabel (n-d) (n+3-d)) :
    let P := chargedQPOriginalP n
    let A := chargedQPLabelA (n-d) (n+3-d) P (chargedQPOriginalHighA n d F0 F1 F2)
    let B := chargedQPLabelB (n-d) (n+3-d) (chargedQPOriginalHighB n d F0 F1 F2)
    let C₀ := chargedQPLabelC (n-d) (n+3-d)
    (A r*X^k+B r*(X^k).derivative+C₀ r*(X^k).derivative.derivative).natDegree≤
      2*(2*n-1)+(n-2-d) := by
  dsimp only
  cases r with
  | inl i =>
    simp only [chargedQPLabelA,chargedQPLabelB,chargedQPLabelC,zero_mul,add_zero]
    exact chargedQPEq6ByCountRow_degree (n-d) (n-2-d) (2*(2*n-1)) k (by omega) hk i
  | inr i =>
    simp only [chargedQPLabelA,chargedQPLabelB,chargedQPLabelC,chargedQPOriginalHighA,
      chargedQPOriginalHighB,chargedQPOriginalP]
    rw [←hC i]
    have hM : ((2*(2*n-1):ℕ):ℂ)+((((n-2-d)+2:ℕ)):ℂ)=
        ((2*(2*n-1)+(n-2-d)+2:ℕ):ℂ) := by
      push_cast
      ring
    rw [hM]
    exact chargedQPSecondPhysicalRow_degree (2*(2*n-1)) (n-2-d) k
      (F0 i) (F1 i) (F2 i) hk (hF i).1 (hF i).2.1 (hF i).2.2

end FQHEResearch
