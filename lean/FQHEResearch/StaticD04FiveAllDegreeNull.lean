import FQHEResearch.StaticD05DeltaNull
import FQHEResearch.StaticD05FirstFiveOriginal

namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane MvPolynomial
open scoped StaticD04
open Filter
noncomputable section

private theorem rel_sum {n d : ℕ} {ι : Type*} (S : Finset ι) (f : ι → P n)
    (hf : ∀ i ∈ S, Relative n d (f i)) : Relative n d (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Relative.zero (n := n) d)
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem rel_pow {n d : ℕ} {f : P n} (hf : Relative n d f) (a : ℕ) :
    Relative n (d*a) (f^a) := by
  induction a with
  | zero => simpa using (Relative.const (n := n) 1)
  | succ a ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul hf

private def centered5 (i : Fin 5) : P 5 :=
  ∑ j : Fin 5, (X i-X j)

private def power5 (d : ℕ) : P 5 :=
  ∑ i : Fin 5, (centered5 i)^d

private theorem centered_relative (i : Fin 5) : Relative 5 1 (centered5 i) := by
  unfold centered5
  apply rel_sum
  intro j _
  simpa using relative_difference_pow j i 1

private theorem power_relative (d : ℕ) : Relative 5 d (power5 d) := by
  unfold power5
  apply rel_sum
  intro i _
  simpa using rel_pow (centered_relative i) d

private theorem rename_centered (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    rename σ (centered5 i) = centered5 (σ i) := by
  unfold centered5
  simp only [map_sum,map_sub,rename_X]
  exact Equiv.sum_comp σ (fun j => (X (σ i)-X j : P 5))

private theorem rename_power (σ : Equiv.Perm (Fin 5)) (d : ℕ) :
    rename σ (power5 d) = power5 d := by
  unfold power5
  simp only [map_sum,map_pow,rename_centered]
  exact Equiv.sum_comp σ (fun i => (centered5 i)^d)

private def readPoint (i : Fin 5) : ℂ := if i=0 then 1 else 0

private theorem power2_ne : power5 2 ≠ 0 := by
  intro h
  have he := congrArg (eval readPoint) h
  have h20 : (2 : Fin 5) ≠ 0 := by decide
  norm_num [power5,centered5,readPoint,Fin.sum_univ_succ,h20] at he

private theorem power3_ne : power5 3 ≠ 0 := by
  intro h
  have he := congrArg (eval readPoint) h
  have h20 : (2 : Fin 5) ≠ 0 := by decide
  norm_num [power5,centered5,readPoint,Fin.sum_univ_succ,h20] at he

/-- Literal D.15 null direction in every degree past the quadratic/cubic
semigroup threshold, not merely the subsequence of D05. -/
theorem delta5_all_large_null {p M : ℕ} (hp : 1≤p)
    (hM : 10*(p+1)+2≤M) :
    ∃ x : P 5, x ∈ units 5 p M ∧ connected p M x = 0 := by
  let r := M-10*(p+1)
  let b := r%2
  let a := (r-3*b)/2
  have hr : 2*a+3*b=r := by dsimp [a,b,r]; omega
  let D : P 5 := chargedVandermonde
  let f : P 5 := D^(p+1) * ((power5 2)^a * (power5 3)^b)
  let c : ℂ := (‖f‖⁻¹ : ℝ)
  let x : P 5 := C c * f
  letI : NoZeroDivisors (P 5) :=
    FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 5
  have hf : f≠0 :=
    mul_ne_zero (pow_ne_zero _ delta5_ne_zero)
      (mul_ne_zero (pow_ne_zero _ power2_ne) (pow_ne_zero _ power3_ne))
  have hd : Relative 5 M f := by
    have h := (delta5_power_relative (p+1)).mul
      ((rel_pow (power_relative 2) a).mul (rel_pow (power_relative 3) b))
    change Relative 5 (10*(p+1)+(2*a+3*b)) f at h
    rwa [hr,show 10*(p+1)+r=M by dsimp [r]; omega] at h
  have hrel : Relative 5 M x := hd.scale c
  have hphys : Physical p x := by
    intro i j hij
    have hD : Physical p (D^(p+1)) := by
      simpa only [Nat.mul_zero,Nat.add_zero] using delta5_power_physical hp 0
    change rename (Equiv.swap i j) (C c * (D^(p+1) *
      ((power5 2)^a * (power5 3)^b))) =
      (-1 : P 5)^(p-1) * (C c * (D^(p+1) * ((power5 2)^a * (power5 3)^b)))
    rw [map_mul,rename_C,map_mul,hD i j hij,map_mul,map_pow,map_pow,
      rename_power,rename_power]
    ring
  have hnorm : ‖x‖=1 := by
    change ‖C c * f‖=1
    rw [C_mul',norm_smul]
    change ‖((‖f‖⁻¹ : ℝ) : ℂ)‖ * ‖f‖=1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg f))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)
  have hdiv (i j : Fin 5) (h : i<j) : (X j-X i)^p ∣ x := by
    have hD : (X j-X i)^p ∣ D^(p+1) :=
      (pow_dvd_pow _ (by omega : p≤p+1)).trans
        (pow_dvd_pow_of_dvd (delta5_pair_dvd i j h) (p+1))
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hD _) _
  refine ⟨x,?_,connected_zero_of_all_pairs hrel hdiv⟩
  rw [units_eq]
  exact ⟨hrel,hphys,hnorm⟩

/-- D04 positive-width all-M result for p=1,2. This does not identify
the exact cluster-difference constant δₚ or the p=2 numerical threshold. -/
theorem five_width_all_large_small_p {p : ℕ} (hp : p=1 ∨ p=2) :
    ∃ γ : ℝ, 0<γ ∧ ∀ᶠ M : ℕ in atTop, γ/2≤width 5 p M := by
  obtain ⟨γ,hγ,hg⟩ := five_connected_positive_eventually hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 hg
  refine ⟨γ,hγ,?_⟩
  filter_upwards [eventually_ge_atTop (N+4*(p-1)+10*(p+1)+2)] with M hM
  let n := M-4*(p-1)
  have hn : N≤n := by dsimp [n]; omega
  have he : n+4*(p-1)=M := by dsimp [n]; omega
  have hT := hN n hn
  rw [he] at hT
  obtain ⟨x,hx,hz⟩ := delta5_all_large_null (by omega : 1≤p)
    (by omega : 10*(p+1)+2≤M)
  have hW := five_width_ge_difference hp hT.1 hx
  rw [hz,sub_zero] at hW
  exact hT.2.trans hW

end
end FQHEResearch.StaticD05.Sector
