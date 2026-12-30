import FQHEResearch.StaticD02Extract

/-! Descent at fixed physical displacement scale, lowering only the polynomial degree. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

def flux (q m : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 => q + flux q m k

theorem flux_eq (q m p : ℕ) : flux q m p = p*q + m := by
  induction p with
  | zero => simp [flux]
  | succ p ih => rw [flux, ih, Nat.succ_mul]; omega

def multiply (q m : ℕ) : (p : ℕ) → Table (q+1) m →ₗ[ℂ] Table (q+1) (flux q m p)
  | 0 => LinearMap.id
  | k+1 => J q (flux q m k) ∘ₗ multiply q m k

theorem multiply_injective (q m p : ℕ) : Function.Injective (multiply q m p) := by
  induction p with
  | zero => exact fun _ _ h => h
  | succ p ih => exact (J_injective q _).comp ih

theorem multiply_sector (p : ℕ) (T : Table (q+1) m) :
    multiply q m p T ∈ sector p (q+1) (flux q m p) ↔ T ∈ sector 0 (q+1) m := by
  induction p with
  | zero => rfl
  | succ p ih => exact (sector_J_iff _).trans ih

theorem multiply_wave (p : ℕ) (T : Table (q+1) m) :
    wave _ _ (multiply q m p T) = delta (q := q) u v ^ p * wave _ _ T := by
  induction p with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ p ih =>
    change wave _ _ (J q _ (multiply q m p T)) = _
    unfold wave at ih ⊢
    rw [expand_J, pow_succ', mul_assoc, ih]

theorem multiply_vanish (M p : ℕ) (T : Table (q+1) m)
    (e : Pair (q+1)) (s : Sample (q+1)) :
    Vanish p (pairAt M e s (multiply q m p T)) := by
  induction p with
  | zero => intro a b hab; omega
  | succ p ih =>
    change Vanish (p+1) (pairAt M e s (J q _ (multiply q m p T)))
    rw [pairAt_J, delta_frame]
    exact ih.mul (delta_at_zero _ _ _)

theorem descend {M : ℕ} (hM : 0 < M) (T : Table (q+1) (flux q m p))
    (ht : T ∈ sector p (q+1) (flux q m p)) (hv : CleanZero p M T) :
    ∃ U : Table (q+1) m, U ∈ sector 0 (q+1) m ∧ multiply q m p U = T := by
  induction p with
  | zero => exact ⟨T,ht,rfl⟩
  | succ p ih =>
    obtain ⟨W,rfl⟩ := extract_J (m := flux q m p) hM T ht hv
    have hw : CleanZero p M W := by
      intro e s z hs hr
      have hh := hv e s z hs hr
      rw [pairAt_J, delta_frame] at hh
      exact hh.cancel (delta_at_zero _ _ _) (delta_at_one hM hs hr)
    obtain ⟨U,hu,rfl⟩ := ih W ((sector_J_iff W).mp ht) hw
    exact ⟨U,hu,rfl⟩

end
end FQHEResearch.StaticD02
