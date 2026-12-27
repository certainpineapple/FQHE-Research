import FQHEResearch.JainA06ShellFamily

/-! §14. The reduced directions meet the closed-shell hypotheses.
At the lowest triple deficit, any one nonzero coefficient of the
column gives a fixed functional on the pair-allowed peak space. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA02PhysicalAdjoint JainA02FluxHilbert JainA05LocalKernel

variable {p k : ℕ}

theorem large_flux (p : ℕ) {s : ℕ} (hs : 1 ≤ s) : 5*p+1 ≤ cap p s := by
  cases s with
  | zero => omega
  | succ n =>
    change 5*p+1 ≤ flux n p
    have h := Nat.mul_le_mul_left p (show 5 ≤ 2*(n+3)-1 by omega)
    unfold flux
    omega

theorem fixed_column (hp : 1 ≤ p) (hl : 2 ≤ k) (hu : k ≤ 4) :
    FixedTest p k (deficit p k) (fun s => singleColumn (cap p s) hp hl hu) := by
  obtain ⟨d,hd⟩ := exists_coeff_ne_zero (column_spec hp hl hu).1
  refine ⟨lcoeff ℂ d,?_⟩
  intro s hv f hb ht
  by_cases hn : f.val = 0
  · rw [hn,map_zero,map_zero]
  rw [peak_flux_iff] at ht
  obtain ⟨_,a,ha⟩ := column_line hp hl hu hb hn (congrArg Subtype.val ht.1)
    ((weight_grade f).mp ht.2) (column_spec hp hl hu).2.2.2.2
  let q := singleColumn (cap p s) hp hl hu
  have he : physicalEquiv _ _ f = a • q.v := realize_multiple ha
  have hi : @inner ℂ _ _ q.v q.v ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
  change reading q f.val = 0 ↔ coeff d f.val = 0
  rw [reading_inner,he,inner_smul_right,ha,coeff_C_mul,mul_eq_zero,mul_eq_zero]
  simp only [hi,hd,or_false]

theorem column_stats (M : ℕ) (hp : 1 ≤ p) (hl : 2 ≤ k) (hu : k ≤ 4) :
    Statistics p ((physicalEquiv _ _).symm (singleColumn M hp hl hu).v).val := by
  classical
  change Statistics p ((physicalEquiv k M).symm (realize M (column p k))).val
  unfold realize
  split
  · rw [LinearEquiv.symm_apply_apply]
    exact (column_spec hp hl hu).2.1.stats
  · rw [(physicalEquiv k M).symm.map_zero]
    exact fun σ => by simp

noncomputable def columnTerm (hp : 1 ≤ p) (hl : 2 ≤ k) (hu : k ≤ 4) : ShellTerm p where
  k := k
  order := hl
  m := deficit p k
  q s := singleColumn (cap p s) hp hl hu
  degree _ := rfl
  present := by
    refine ⟨1,fun s hs => column_nonzero hp hl hu ?_⟩
    have := large_flux p hs
    unfold bottomFlux
    split_ifs <;> omega
  tripleStats := fun _ _ s => column_stats _ hp hl hu
  tripleFixed := fun _ _ => fixed_column hp hl hu

noncomputable def sixTerm (hp : 1 ≤ p) : ShellTerm p where
  k := 5
  order := by decide
  m := 15*p+3
  q s := sixDirection p (cap p s)
  degree _ := rfl
  present := ⟨1,fun _ h => six_nonzero hp (large_flux p h)⟩
  tripleStats := by intro h; omega
  tripleFixed := by intro h; omega

noncomputable def fourTerms (hp : 1 ≤ p) : Fin 4 → ShellTerm p :=
  ![columnTerm hp (k:=2) (by decide) (by decide),
    columnTerm hp (k:=3) (by decide) (by decide),
    columnTerm hp (k:=4) (by decide) (by decide), sixTerm hp]

theorem four_terms_unique (hp : 1 ≤ p) : UniqueShells (fourTerms hp) := by
  intro s f hf
  have he : shellList (fourTerms hp) s = reduced hp (cap p s) := by
    funext i
    rcases i with i|i
    · rfl
    · fin_cases i <;> rfl
  rw [← target_shell hp s f hf,
    ← shell_hamiltonian (fourTerms hp) s (fun _ => 1) (fun _ => one_pos) f hf,he,
    hamiltonian_zero_iff _ _ (fun _ => one_pos),reduced_levels hp f hf]
  rfl

end FQHEResearch.JainA06
