import FQHEResearch.StaticD05ReverseClusterSliceWave
import FQHEResearch.StaticD05ReverseClusterSliceFactor
import FQHEResearch.StaticD05RelativeUniformVacuum
import FQHEResearch.StaticD04AxisOccupied

/-! Actual local sector extraction at fixed spectator degree. The
uniform center projection enforces the original Relative predicate,
not merely a homogeneous total degree. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

theorem cluster_right_slice_product (r : Fin a ⊕ Fin b ≃ Fin s)
    (v : Index b) (f : P a) (g : P b) :
    clusterRightSlice r v (rename (clusterLeft r) f*rename (clusterRight r) g)=
      coeff v g • f := by
  induction g using MvPolynomial.induction_on' with
  | add g h hg hh =>
    rw [map_add,mul_add,cluster_right_slice_add,hg,hh,coeff_add,add_smul]
  | monomial w c =>
    have h : monomial w c=c • (monomial w 1 : P b) := by
      rw [smul_monomial,smul_eq_mul,mul_one]
    rw [h,map_smul,mul_smul_comm,cluster_right_slice_smul,
      cluster_right_slice_factor,coeff_smul,coeff_monomial]
    by_cases he : w=v
    · subst w; simp
    · simp [he,Ne.symm he]

@[simp] theorem clusterPattern_false (r : Fin a ⊕ Fin b ≃ Fin s) :
    clusterPattern r (fun _=>false) (fun _=>false)=(fun _=>false) := by
  funext k
  unfold clusterPattern
  cases r.symm k <;> rfl

theorem cluster_slice_wave_grade (r : Fin a ⊕ Fin b ≃ Fin s)
    {d e : ℕ} {x : P s} {F : Wave s} (hF : F∈Lifts (d+e) x)
    (v : Index b) (w : Pattern b) (hv : (∑ j,v j)=e+bars w)
    (u : Pattern a) : (clusterSliceWave r v w F u).IsHomogeneous (d+bars u) := by
  have h := cluster_right_slice_grade r v (hF.2 (clusterPattern r u w)).grade
  have hb : bars (clusterPattern r u w)=bars u+bars w := by
    rw [bars_cluster_split r]
    have hL : clusterPattern r u w ∘ clusterLeft r=u := funext (clusterPattern_left r u w)
    have hR : clusterPattern r u w ∘ clusterRight r=w := funext (clusterPattern_right r u w)
    rw [hL,hR]
  rw [hb,hv,show d+e+(bars u+bars w)-(e+bars w)=d+bars u by omega] at h
  exact h

def vacuumSliceWave (r : Fin a ⊕ Fin b ≃ Fin s) (ctr : Axis a)
    (v : Index b) (w : Pattern b) (F : Wave s) : Wave a :=
  fun u=>axisVacuum ctr (clusterSliceWave r v w F u)

theorem vacuum_slice_wave_mem (r : Fin a ⊕ Fin b ≃ Fin s)
    {d e : ℕ} {x : P s} {F : Wave s} (hF : F∈Lifts (d+e) x)
    (ctr : Axis a) (hc : dot ctr ctr=1) (hconst : ∀ i j,ctr i=ctr j)
    (v : Index b) (w : Pattern b) (hv : (∑ j,v j)=e+bars w) :
    vacuumSliceWave r ctr v w F ∈ Lifts d (vacuumSliceWave r ctr v w F (fun _=>false)) := by
  refine ⟨rfl,fun u => ?_⟩
  exact axisVacuum_relative ctr hc hconst (cluster_slice_wave_grade r hF v w hv u)

theorem vacuum_slice_wave_lowest_product (r : Fin a ⊕ Fin b ≃ Fin s)
    {d e : ℕ} {f : P a} {g : P b} {F : Wave s}
    (hF : F∈Lifts (d+e) (rename (clusterLeft r) f*rename (clusterRight r) g))
    (ctr : Axis a) (hc : dot ctr ctr=1) (hf : lower ctr f=0) (v : Index b) :
    vacuumSliceWave r ctr v (fun _=>false) F (fun _=>false)=coeff v g • f := by
  unfold vacuumSliceWave clusterSliceWave
  rw [clusterPattern_false,hF.1,cluster_right_slice_product,axisVacuum_smul,
    axisVacuum_of_lower_zero ctr hc hf]

end
end FQHEResearch.StaticD05
