import FQHEResearch.JainJK02Original

namespace FQHEResearch.JainJK02DirectionNonzero
open JainJK02Original JainJK02LiteralHamiltonian JainJK02WeightedLower
open JainJK02PhysicalKernel JainJK02NormalizedMultiplet JainJK02DirectionalAt
open JainJK02RieszAt JainJK02Curve JainJK02Distinct
open JainA02OriginalEq13 JainA02PhysicalHilbert JainA02FluxBasis
open JainA02LadderAlgebra JainA02FluxOperators JainActualPartial

theorem directionalQAt_zero_direction {N M : ℕ} {J : Type*} [Fintype J]
    (e : Fin (N+1)≃Fin 6⊕J) (p : ℕ) (t : ℂ) (h : localDirectionAt p M t=0)
    (x : H N M) : directionalQAt e p M t x=0 := by
  apply (directionalQAt_zero_iff e p M t x).mpr
  intro v r
  rw [h]
  have hz : descent (transport (lowerFlux (N:=5) (M:=M) Finset.univ)) r 0=0 := by
    induction r with
    | zero=>rfl
    | succ r ih=>rw [descent,ih,map_zero]
  rw [hz,inner_zero_left]

/-- The local highest multiplicity direction is actually present at
every physical flux and every prescribed t, not merely a conditional
projector convention.  Otherwise the two distinct endpoint rays would
both be selected by the same Hamiltonian. -/
theorem localDirectionAt_ne (k p : ℕ) (hp : 0<p) (t : ℝ) (ht : 3≤t) (hu : t≤4) :
    localDirectionAt p (flux k p) (t:ℂ)≠0 := by
  intro hz
  let u : ℝ := if t=3 then 4 else 3
  have hu3 : 3≤u := by dsimp [u]; split <;> norm_num
  have hu4 : u≤4 := by dsimp [u]; split <;> norm_num
  have hne : u≠t := by
    dsimp [u]
    split
    · rename_i h
      rw [h]
      norm_num
    · rename_i h
      exact Ne.symm h
  let f:=physicalCurve k p hp (u:ℂ)
  have hm : f∈lowerKernel k p := by
    unfold f physicalCurve lowerKernel
    exact LinearMap.mem_range.mpr ⟨_,rfl⟩
  have hV : ∀ j:ℕ,2≤j→j≤5→∀ a<JainA02PhysicalH0.cutoff p j,0<(fun (_ _ : ℕ)=>(1:ℝ)) j a := by
    intros; norm_num
  obtain ⟨hpar,h0⟩:=(lowerKernel_iff k p (fun _ _=>1) hV f).mp hm
  have hQ (S : Finset (Fin (N k+1))) :
      QAtT p (t:ℂ) S (physicalEquiv _ _ f)=0 := by
    unfold QAtT
    split
    · exact directionalQAt_zero_direction _ p _ hz _
    · simp
  have hL : literalH p (t:ℂ) (fun _ _=>1) 1 (physicalEquiv _ _ f)=0 := by
    unfold literalH
    simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,h0,zero_add]
    apply Finset.sum_eq_zero
    intro S _
    rw [(subsetAt_zero_iff p (t:ℂ) S _).mpr (hQ S),smul_zero]
  obtain ⟨c,hc⟩:=(literalH_curve_line k p hp t ht hu (fun _ _=>1) 1 hV (by norm_num) f hpar).mp hL
  change (physicalCurve k p hp (u:ℂ)).val=_ at hc
  rw [physicalCurve_val,← map_smul] at hc
  have he : curveState k p hp (u:ℂ)=c•curveState k p hp (t:ℂ) := by
    apply Subtype.ext
    exact (particleComplexEquiv (k+2)).injective hc
  exact hne (curve_ray_injective k p hp u t hu3 ht c he)

end FQHEResearch.JainJK02DirectionNonzero
