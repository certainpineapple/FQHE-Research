import FQHEResearch.JainSphereProjectionActual

/-! Paper III, X.3. Single-particle sphere projections of homogeneous
spinors, allowing arbitrary conjugate degree. The signed Fourier charge
selects one diagonal of the map from Jastrow to LLL monomials. -/

namespace FQHEResearch.Promotion
open JainProjectionWeights JainSphereChart JainSphereProjectionActual

structure Mode (m : ℕ) where
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ
  balance : u + v = m + (a + b)

abbrev Row (P m : ℕ) := Fin (P+1) → Fin (P+m+1) → ℂ

variable {m : ℕ}

def Mode.depth (w : Mode m) := w.a + w.b

noncomputable def Mode.spinor (w : Mode m) (x φ : ℝ) :=
  star (hol w.a w.b x φ) * hol w.u w.v x φ

def Mode.R (w : Mode m) (P k : ℕ) := w.a + (w.u + (P-k))
def Mode.S (w : Mode m) (k : ℕ) := w.b + (w.v + k)
def Mode.K (w : Mode m) (k : ℕ) := -(w.b : ℤ) + (w.v + (k:ℤ))

theorem Mode.mul (w : Mode m) (P k : ℕ) (x φ : ℝ) :
    w.spinor x φ * hol (P-k) k x φ =
      chartMode (w.R P k) (w.S k) (w.K k) x φ := by
  simp only [spinor, mul_assoc, hol_mul, hol, chartMode_conj, chartMode_mul,
    Nat.cast_add, R, S, K, add_assoc]

noncomputable def Mode.row (w : Mode m) (P : ℕ) : Row P m :=
  fun k j => projectedCoeff (P+m-j.val) j.val (chartMode (w.R P k) (w.S k) (w.K k))

theorem Mode.off (w : Mode m) {P : ℕ} (k : Fin (P+1)) (j : Fin (P+m+1))
    (h : j.val + w.b ≠ w.v + k.val) : w.row P k j = 0 := by
  unfold row projectedCoeff hol
  rw [modeInner_offdiag _ _ _ _ _ _ (by unfold K; omega), zero_div]

theorem Mode.diag (w : Mode m) {P : ℕ} (k : Fin (P+1)) (j : Fin (P+m+1))
    (h : j.val + w.b = w.v + k.val) :
    w.row P k j = (sphereNorm (w.u + (P-k.val)) (w.v+k.val) : ℂ) /
      sphereNorm (P+m-j.val) j.val := by
  have ht := w.balance
  unfold row projectedCoeff
  rw [hol_norm_actual, show w.K k.val = (j.val:ℤ) by unfold K; omega]
  congr 1
  exact modeInner_diag _ _ _ _ _ _ _ (by unfold R; omega) (by unfold S; omega)

theorem Mode.ne (w : Mode m) {P : ℕ} (k : Fin (P+1)) (j : Fin (P+m+1))
    (h : j.val + w.b = w.v + k.val) : w.row P k j ≠ 0 := by
  rw [w.diag k j h]
  exact div_ne_zero (by exact_mod_cast sphereNorm_ne _ _) (by exact_mod_cast sphereNorm_ne _ _)

def Mode.raise (w : Mode m) : Mode m :=
  ⟨w.u,w.v+1,w.a,w.b+1,by have := w.balance; omega⟩

theorem Mode.raise_row (w : Mode m) {P : ℕ} (k : Fin (P+1)) (j : Fin (P+m+1)) :
    (((P+m+w.depth : ℕ) : ℂ)+2) * w.raise.row P k j =
      ((w.v:ℂ)+k.val+1) * w.row P k j := by
  by_cases h : j.val + w.b = w.v + k.val
  · rw [w.diag k j h, w.raise.diag k j (by simp only [raise]; omega),
      ← mul_div_assoc, ← mul_div_assoc]
    have ht : P+m+w.depth = (w.u+(P-k.val))+(w.v+k.val) := by
      unfold depth
      have := w.balance
      omega
    rw [ht,show w.raise.v+k.val = w.v+k.val+1 by simp only [raise]; omega]
    have hh := congrArg (fun r : ℝ => (r:ℂ))
      (sphereNorm_v_scaled (w.u+(P-k.val)) (w.v+k.val))
    push_cast at hh ⊢
    exact congrArg (fun c : ℂ => c / (sphereNorm (P+m-j.val) j.val:ℂ)) hh
  · rw [w.off k j h,w.raise.off k j (by simp only [raise]; omega),mul_zero,mul_zero]

end FQHEResearch.Promotion
