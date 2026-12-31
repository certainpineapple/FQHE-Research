import FQHEResearch.StaticD05LowestNull
import FQHEResearch.JainA05RowPermutation

namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane MvPolynomial
open scoped StaticD04
noncomputable section
set_option maxHeartbeats 1500000

private def edges5 : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun e => e.1 < e.2

private abbrev D : P 5 := chargedVandermonde

private theorem delta5_eq : D = ∏ e ∈ edges5, (X e.2 - X e.1 : P 5) := rfl

private theorem relative_edges (S : Finset (Fin 5 × Fin 5)) :
    Relative 5 S.card (∏ e ∈ S, (X e.2 - X e.1 : P 5)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Relative.const (n := 5) 1)
  | @insert e S he ih =>
    rw [Finset.card_insert_of_not_mem he,Finset.prod_insert he]
    exact Relative.step e.1 e.2 ih

theorem delta5_relative : Relative 5 10 D := by
  rw [delta5_eq]
  have hc : edges5.card = 10 := by decide
  simpa only [hc] using relative_edges edges5

theorem delta5_power_relative (r : ℕ) : Relative 5 (10*r) (D^r) := by
  induction r with
  | zero => simpa using (Relative.const (n := 5) 1)
  | succ r ih =>
    rw [pow_succ,Nat.mul_succ]
    exact ih.mul delta5_relative

theorem delta5_ne_zero : D ≠ 0 := by
  change chargedVandermonde (q:=5) ≠ 0
  rw [JainA05RowPermutation.charged_eq_Delta 4]
  exact JainA02PhysicalDelta.Delta_ne 4

theorem delta5_pair_dvd (i j : Fin 5) (h : i < j) :
    (X j - X i : P 5) ∣ D := by
  rw [delta5_eq]
  have hm : (i,j) ∈ edges5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  let g : Fin 5 × Fin 5 → P 5 := fun e => X e.2 - X e.1
  change g (i,j) ∣ ∏ e ∈ edges5, g e
  exact Finset.dvd_prod_of_mem g hm

theorem delta5_power_physical {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    Physical p (D^(p+1+2*k)) := by
  intro i j hij
  have hr : rename (Equiv.swap i j) D = (-1 : P 5)*D := by
    change rename (Equiv.swap i j) (chargedVandermonde (q:=5)) = (-1 : P 5)*chargedVandermonde
    rw [JainA05RowPermutation.charged_eq_Delta 4,
      JainA02PhysicalDelta.Delta_rename,Equiv.Perm.sign_swap hij] <;> norm_num
  have hs : (-1 : P 5)^(p+1+2*k) = (-1)^(p-1) := by
    rw [show p+1+2*k = (p-1)+2*(k+1) by omega,pow_add,pow_mul]
    simp
  rw [map_pow,hr,mul_pow,hs]

theorem delta5_normalized_null {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    ∃ x : P 5, x ∈ units 5 p (10*(p+1+2*k)) ∧
      connected p (10*(p+1+2*k)) x = 0 := by
  let r := p+1+2*k
  let f : P 5 := D^r
  let c : ℂ := (‖f‖⁻¹ : ℝ)
  let x : P 5 := C c * f
  letI : NoZeroDivisors (P 5) :=
    FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 5
  have hf : f ≠ 0 := pow_ne_zero _ delta5_ne_zero
  have hrel : Relative 5 (10*r) x := (delta5_power_relative r).scale c
  have hphys : Physical p x := by
    intro i j hij
    change rename (Equiv.swap i j) (C c * f) = (-1 : P 5)^(p-1)*(C c*f)
    have hfphys : Physical p f := delta5_power_physical hp k
    rw [map_mul,rename_C,hfphys i j hij]
    ring
  have hnorm : ‖x‖ = 1 := by
    change ‖C c * f‖ = 1
    rw [C_mul',norm_smul]
    change ‖((‖f‖⁻¹ : ℝ) : ℂ)‖ * ‖f‖ = 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg f))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)
  have hd (i j : Fin 5) (h : i<j) : (X j-X i)^p ∣ x := by
    have hd' : (X j-X i)^p ∣ f :=
      (pow_dvd_pow _ (by dsimp [r]; omega : p ≤ r)).trans
        (pow_dvd_pow_of_dvd (delta5_pair_dvd i j h) r)
    exact dvd_mul_of_dvd_right hd' _
  refine ⟨x,?_,connected_zero_of_all_pairs hrel hd⟩
  rw [units_eq]
  exact ⟨hrel,hphys,hnorm⟩

end
end FQHEResearch.StaticD05.Sector
