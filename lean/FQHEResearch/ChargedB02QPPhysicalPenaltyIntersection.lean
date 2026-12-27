import FQHEResearch.ChargedB02QPPhysicalTrimerPenaltyIdeal

namespace FQHEResearch
open scoped BigOperators
open JainA02PhysicalH0 JainA02PhysicalHilbert JainA02FluxBasis

/-- The literal positive three-body sum with original cutoff five.
No other cluster penalties are included. -/
noncomputable def chargedQPTrimerHamiltonian {N M : ℕ} (g : ℝ) :
    H N M→ₗ[ℂ]H N M :=
  ∑ S∈(Finset.univ.filter (fun S : Finset (Fin (N+1))=>S.card=3)),
    (g:ℂ)•lowProjector S 5

theorem chargedQPTrimerHamiltonian_expectation {N M : ℕ} (g : ℝ) (x : H N M) :
    (@inner ℂ _ _ x (chargedQPTrimerHamiltonian g x)).re=
      ∑ S∈(Finset.univ.filter (fun S : Finset (Fin (N+1))=>S.card=3)),
        g*‖lowProjector S 5 x‖^2 := by
  unfold chargedQPTrimerHamiltonian
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,inner_smul_right,smul_eq_mul]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,lowProjector_expectation]

theorem chargedQPTrimerHamiltonian_component_zero {N M : ℕ} (g : ℝ) (hg : 0<g)
    (x : H N M) (hx : chargedQPTrimerHamiltonian g x=0)
    (S : Finset (Fin (N+1))) (hS : S.card=3) : lowProjector S 5 x=0 := by
  classical
  have hm : S∈(Finset.univ.filter (fun S : Finset (Fin (N+1))=>S.card=3)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩
  have he := chargedQPTrimerHamiltonian_expectation g x
  rw [hx,inner_zero_right,Complex.zero_re] at he
  have hle := Finset.single_le_sum (f:=fun T : Finset (Fin (N+1))=>g*‖lowProjector T 5 x‖^2)
    (fun T hT=>mul_nonneg hg.le (sq_nonneg _)) hm
  rw [←he] at hle
  have hz := le_antisymm hle (mul_nonneg hg.le (sq_nonneg ‖lowProjector S 5 x‖))
  exact norm_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hz).resolve_left hg.ne'))

theorem chargedQPHeadTriple_card (q : ℕ) : (chargedQPHeadTriple q).card=3 := by
  classical
  have h01 : (0 : Fin (q+3))≠1 := by
    intro h; have hv := congrArg Fin.val h; change 0=1 at hv; omega
  have h02 : (0 : Fin (q+3))≠2 := by
    intro h; have hv := congrArg Fin.val h; change 0=2 at hv; omega
  have h12 : (1 : Fin (q+3))≠2 := by
    intro h; have hv := congrArg Fin.val h; change 1=2 at hv; omega
  simp [chargedQPHeadTriple,h01,h02,h12]

/-- Actual three-body positive sum kernel excludes every nonzero
physical −d projection in nonzero-pair branch. The physical state
f is in the finite sphere FluxSpace at its actual flux M; its
polynomial equality to projection is the membership-in-image
condition, not a hypothesis of vanishing or injection. -/
theorem chargedQPTrimerPair_penalty_intersection_zero
    (p h a M : ℕ) (P : ℂ) (Ahi Bhi : Fin a→Polynomial ℂ)
    (hP : ((h+1:ℕ):ℂ)*(9/11)+((p+1:ℕ):ℂ)*(1/2)≠P)
    (F : chargedB02HighIndex (0+(h+1)) a→ℂ)
    (f : FluxSpace (2*p+1+3*h+1+2) M)
    (he : f.val=chargedQPTrimerPairProjection p (h+1) a P Ahi Bhi F)
    (g : ℝ) (hg : 0<g)
    (hzero : chargedQPTrimerHamiltonian g (physicalEquiv (2*p+1+3*h+1+2) M f)=0) :
    F=0 := by
  have hp := chargedQPTrimerHamiltonian_component_zero g hg _ hzero
    (chargedQPHeadTriple (2*p+1+3*h+1)) (chargedQPHeadTriple_card _)
  apply chargedQPTrimerPairReadout_detects p (h+1) a P Ahi Bhi hP F
  intro z v
  have hz := chargedQPPhysicalTrimerPenalty_zero_extract (2*p+1+3*h+1) M f hp (z 0)
  change chargedTripleExtract (2*p+1+3*h+1) (z 0) f.val=0 at hz
  rw [he] at hz
  change chargedQPLowerPairReadout p v
    (chargedQPTrimerReadout (2*p+1) h (Fin.tail z)
      (chargedTripleExtract (2*p+1+3*h+1) (z 0)
        (chargedQPTrimerPairProjection p (h+1) a P Ahi Bhi F)))=0
  rw [hz,map_zero,map_zero]

/-- Actual positive trimer sum kernel exclusion in entirely-trimer
branch with h+2 trimers; original h_total=2d≥2 is covered. -/
theorem chargedQPAllTrimer_penalty_intersection_zero
    (h a M : ℕ) (P : ℂ) (Ahi Bhi : Fin a→Polynomial ℂ)
    (hP : ((h+2:ℕ):ℂ)*(9/11)≠P)
    (F : chargedB02HighIndex (1+(h+1)) a→ℂ)
    (f : FluxSpace (2+3*h+1+2) M)
    (he : f.val=chargedQPAllTrimerProjection (h+1) a P Ahi Bhi F)
    (g : ℝ) (hg : 0<g)
    (hzero : chargedQPTrimerHamiltonian g (physicalEquiv (2+3*h+1+2) M f)=0) :
    F=0 := by
  have hp := chargedQPTrimerHamiltonian_component_zero g hg _ hzero
    (chargedQPHeadTriple (2+3*h+1)) (chargedQPHeadTriple_card _)
  apply chargedQPAllTrimerReadout_detects (h+1) a P Ahi Bhi hP F
  intro z
  have hz := chargedQPPhysicalTrimerPenalty_zero_extract (2+3*h+1) M f hp (z 0)
  rw [he] at hz
  change chargedQPAllTrimerReadout h (Fin.tail z)
    (chargedTripleExtract (2+3*h+1) (z 0) (chargedQPAllTrimerProjection (h+1) a P Ahi Bhi F))=0
  rw [hz,map_zero]

end FQHEResearch
