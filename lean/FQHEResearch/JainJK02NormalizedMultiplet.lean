import FQHEResearch.JainJK02DirectionalAt
import FQHEResearch.JainA07Resolution

open scoped BigOperators
namespace FQHEResearch.JainJK02NormalizedMultiplet
open JainJK02RieszAt JainJK02DirectionalAt
open JainA06 JainA07 JainA02PhysicalHilbert JainA01LocalRieszDirection
open JainA02LadderAlgebra

noncomputable def directionAt (p M : ℕ) (t : ℂ) : Direction 5 M :=
  ⟨sixCut p,localDirectionAt p M t,(localDirectionAt_mem p M t).1⟩

theorem directionAt_spin (p M : ℕ) (t : ℂ) :
    spin2 (directionAt p M t)=6*M-2*sixCut p := rfl

/-- The exact preexisting physical multiplet projector, now at
the variable manuscript row. The coefficient extraction maps in
the old and new physical tensor realizations are definitionally
identical (as in JainA06.six_subset_iff). -/
theorem directionAt_projector_zero {N M : ℕ} {J : Type*} [Fintype J]
    (e : Fin (N+1)≃Fin 6⊕J) (p : ℕ) (t : ℂ) (x : H N M) :
    projector e (directionAt p M t) x=0 ↔ directionalQAt e p M t x=0 := by
  rw [projector_zero_iff,directionalQAt_zero_iff]
  rfl

/-- Exactly the paper's q_{ta}: divided by a!, then by
the physical highest-vector norm and sqrt(binomial(2J,a)).
If its highest vector is absent the zero convention is automatic. -/
noncomputable def normalizedDesc {M : ℕ} (q : Direction 5 M) (s : ℕ) : H 5 M :=
  (((‖q.v‖ * Real.sqrt ((spin2 q).choose s:ℝ))⁻¹ : ℝ):ℂ) • divided q s

theorem normalizedDesc_literal {M : ℕ} (q : Direction 5 M) (s : ℕ) :
    normalizedDesc q s=
      (((‖q.v‖ * (s.factorial:ℝ) * Real.sqrt ((spin2 q).choose s:ℝ))⁻¹ : ℝ):ℂ) • descendant q s := by
  unfold normalizedDesc divided
  rw [smul_smul]
  congr 1
  push_cast
  simp only [mul_inv_rev]
  <;> ring

theorem normalizedDesc_rank_one {M : ℕ} (q : Direction 5 M) (s : ℕ) (x : H 5 M) :
    (@inner ℂ _ _ (normalizedDesc q s) x) • normalizedDesc q s =
      (read q x s / (((spin2 q).choose s:ℂ)*Z q)) • divided q s := by
  let a : ℝ := ‖q.v‖ * Real.sqrt ((spin2 q).choose s:ℝ)
  have ha : a^2=‖q.v‖^2*((spin2 q).choose s:ℝ) := by
    dsimp [a]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hZ : Z q=(‖q.v‖:ℂ)^2 := by
    unfold Z
    rw [inner_self_eq_norm_sq_to_K]
    push_cast <;> rfl
  unfold normalizedDesc
  change (@inner ℂ _ _ (((a⁻¹:ℝ):ℂ)•divided q s) x) •
    (((a⁻¹:ℝ):ℂ)•divided q s)=_
  rw [inner_smul_left,smul_smul]
  change ((starRingEnd ℂ) ((a⁻¹:ℝ):ℂ) * read q x s *
    ((a⁻¹:ℝ):ℂ)) • divided q s=_
  have hcast : (((a^2:ℝ)):ℂ)=((spin2 q).choose s:ℂ)*Z q := by
    rw [ha,hZ]
    push_cast
    ring
  have hs : (starRingEnd ℂ) ((a⁻¹:ℝ):ℂ) = ((a⁻¹:ℝ):ℂ) := by
    change star ((a⁻¹:ℝ):ℂ) = ((a⁻¹:ℝ):ℂ)
    rw [Complex.star_def,Complex.conj_ofReal]
  congr 1
  rw [hs]
  simp only [Complex.ofReal_inv]
  rw [div_eq_mul_inv,← hcast,Complex.ofReal_pow,pow_two,mul_inv_rev]
  <;> ring

/-- Literal finite sum of normalized |q_{ta}><q_{ta}| equals
the actual previously proved all-copies multiplet pick, including
its absent-direction convention. -/
theorem normalizedDesc_sum {M : ℕ} (q : Direction 5 M) (x : H 5 M) :
    pick q x = ∑ s ∈ Finset.range (spin2 q+1),
      (@inner ℂ _ _ (normalizedDesc q s) x)•normalizedDesc q s := by
  unfold pick
  apply Finset.sum_congr rfl
  intro s _
  exact (normalizedDesc_rank_one q s x).symm

end FQHEResearch.JainJK02NormalizedMultiplet
