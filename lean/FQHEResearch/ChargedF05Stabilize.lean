import FQHEResearch.ChargedF05Saturation

/-! W.2 including the vacuum. The order of quantifiers is a fixed
finite window first and all sufficiently large spheres second. -/

open MvPolynomial
namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA08RootValue
open JainA02OriginalEq13 JainA01OriginalHamiltonian

variable {p k ℓ n m : ℕ}

theorem native_ne (k p : ℕ) (hp : 1 ≤ p) : physicalNative k p ≠ 0 := by
  intro he
  have hc := hatState_root k p (p-1) hp
  rw [hat_eq_native k p hp,he,smul_zero,coeff_zero] at hc
  exact pow_ne_zero _ (parameter_ne _) hc.symm

theorem vacuum_column {F : P n} (hF : F ≠ 0) (A : Submodule ℂ (State ℓ 0))
    (hA : ∀ {q : ℕ}, ∀ e : Layout (n+1) 0 q, ∀ d, column ℓ e d F ∈ A) :
    A = ⊤ := by
  obtain ⟨a,ha⟩ := MvPolynomial.ne_zero_iff.mp hF
  obtain ⟨q,⟨e⟩⟩ := exists_layout (Nat.zero_lt_succ n)
  let d (i : Fin (q+1)) := a (e.symm (.inl i))
  have he (x : Fin 0 → Fin ℓ) : join e d x = a := by
    ext j
    obtain ⟨i,rfl⟩ := e.symm.surjective j
    cases i with
    | inl i => exact join_out _ _ _ _
    | inr i => exact Fin.elim0 i
  apply top_unique
  intro v _
  have hv : (v Fin.elim0 / coeff a F) • column ℓ e d F = v := by
    funext x
    rw [Pi.smul_apply,smul_eq_mul,column_apply,he,div_mul_cancel₀ _ ha]
    exact congrArg v (Subsingleton.elim _ _)
  rw [← hv]
  exact A.smul_mem _ (hA e d)

theorem schmidt_eq_disk (hp : 2 ≤ p) (hev : Even p) (hk : shellSize p ℓ ≤ k)
    (hm : m ≤ ℓ) : schmidt k p ℓ m = disk p ℓ m := by
  have hs := lt_trans (middle_large p ℓ).2 (shell_large hk)
  cases m with
  | zero =>
    exact vacuum_column (native_ne (middle p ℓ) p (by omega)) _
      (fun e d => middle_column hp hev hk e d)
  | succ m =>
    exact le_antisymm (schmidt_le (by omega) (by omega)) (positive_sector hp hev hk hm)

theorem all_sectors (hp : 2 ≤ p) (hev : Even p) (ℓ : ℕ) :
    ∃ K, ∀ k ≥ K, ∀ m ≤ ℓ, schmidt k p ℓ m = disk p ℓ m :=
  ⟨shellSize p ℓ,fun _ hk _ hm => schmidt_eq_disk hp hev hk hm⟩

end FQHEResearch.OrbitalWindow
