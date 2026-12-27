import FQHEResearch.JainFullShellRows

namespace FQHEResearch.JainShellCasimir
open FQHEResearch.JainFullShellRows

noncomputable def lambdaUpper (k : ℕ) : ℂ :=
  ((k:ℂ)+2)*((k:ℂ)+4)/4

noncomputable def lambdaLower (k : ℕ) : ℂ :=
  (k:ℂ)*((k:ℂ)+2)/4

noncomputable def pairM (k : ℕ) (j : Fin (k+1)) : ℂ :=
  (k:ℂ)/2-(j.val:ℂ)

/-- J_- J_+ coefficients on the physical spinor pair
(bar-u u^(n-1-j) v^j, bar-v u^(n-2-j) v^(j+1)).
The signs are the conjugate spinor action. -/
noncomputable def ladderPair (k : ℕ) (j : Fin (k+1)) (a b : ℂ) : Prod ℂ ℂ :=
  ((((j.val:ℂ)*((k:ℂ)+2-(j.val:ℂ))+1)*a)-((j.val:ℂ)+1)*b,
    -((k:ℂ)+1-(j.val:ℂ))*a+
      ((j.val:ℂ)+1)*((k:ℂ)+1-(j.val:ℂ))*b)

noncomputable def casimirPair (k : ℕ) (j : Fin (k+1)) (a b : ℂ) : Prod ℂ ℂ :=
  let m := pairM k j
  (m*(m+1)*a+(ladderPair k j a b).1,
   m*(m+1)*b+(ladderPair k j a b).2)

/-- Actual J_z(J_z+1)+J_-J_+ on each interior weight block is
upper eigenvalue minus the single physical trace contribution. -/
theorem casimir_pair_trace (k : ℕ) (j : Fin (k+1)) (F : Full k) :
    casimirPair k j (F.1 j.castSucc) (F.2 j.succ) =
      (lambdaUpper k * F.1 j.castSucc-trace k F j,
       lambdaUpper k * F.2 j.succ-trace k F j) := by
  have hj : j.val ≤ k+1 := by have h := j.isLt; omega
  apply Prod.ext <;> unfold casimirPair pairM ladderPair lambdaUpper trace
  all_goals simp only [Prod.fst,Prod.snd,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub hj] <;> ring

/-- Extreme B_0 and A_{n-1} have no trace and are upper LL:
B_0 is highest weight, A_{n-1} lowest weight. -/
theorem casimir_boundary (k : ℕ) :
    let n : ℂ := (k:ℂ)+2
    (n/2*(n/2+1), (-n/2)*(-n/2+1)+n) =
      (lambdaUpper k,lambdaUpper k) := by
  dsimp [lambdaUpper]
  apply Prod.ext <;> ring

theorem lambda_difference (k : ℕ) :
    lambdaUpper k-(k:ℂ)-2=lambdaLower k := by
  unfold lambdaUpper lambdaLower
  ring

/-- Lower physical rows (u f,v f) are precisely the repeated
interior pair with trace n f, giving spin (n-2)/2. -/
theorem lower_casimir (k : ℕ) (j : Fin (k+1)) (f : Lower k) :
    casimirPair k j ((lower k f).1 j.castSucc) ((lower k f).2 j.succ) =
      (lambdaLower k * f j,lambdaLower k * f j) := by
  have h1 : (Fin.castSucc j : Fin (k+2)).val<k+1 := j.isLt
  have h2 : 0<j.succ.val := by simp
  have ha : (lower k f).1 j.castSucc=f j := by
    unfold lower
    simp only [Prod.fst,dif_pos h1]
    rfl
  have hb : (lower k f).2 j.succ=f j := by
    unfold lower
    simp only [Prod.snd,dif_pos h2]
    congr 1
  rw [casimir_pair_trace,trace_lower,ha,hb]
  simp only [Nat.cast_add,Nat.cast_ofNat]
  apply Prod.ext <;> unfold lambdaLower lambdaUpper <;> ring

/-- Every trace-free upper row has spin n/2 on all interior
blocks (and the two boundary blocks by casimir_boundary). -/
theorem harmonic_casimir (k : ℕ) (j : Fin (k+1)) (F : Full k)
    (h : ∀ i,trace k F i=0) :
    casimirPair k j (F.1 j.castSucc) (F.2 j.succ) =
      (lambdaUpper k*F.1 j.castSucc,lambdaUpper k*F.2 j.succ) := by
  rw [casimir_pair_trace,h j]
  simp

theorem upper_casimir (k : ℕ) (j : Fin (k+1)) (g : Upper k) :
    casimirPair k j ((upper k g).1 j.castSucc) ((upper k g).2 j.succ) =
      (lambdaUpper k*(upper k g).1 j.castSucc,
       lambdaUpper k*(upper k g).2 j.succ) :=
  harmonic_casimir k j (upper k g) (trace_upper k g)

end FQHEResearch.JainShellCasimir
