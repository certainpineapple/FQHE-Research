import FQHEResearch.StaticD04Euler
import FQHEResearch.StaticD05Relative
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Concrete finite-dimensional space of actual homogeneous
oscillator waves. Finite dimension is proved by a bounded
coefficient embedding, not assumed for the full polynomial space. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def actualWaveDegreeSpace (s M : ℕ) : Submodule ℂ (Wave s) where
  carrier := {F | Degree M F}
  zero_mem' := fun b=>isHomogeneous_zero _ _ _
  add_mem' := by
    intro F G hF hG b
    exact (hF b).add (hG b)
  smul_mem' := by
    intro c F hF b
    change (c • F b).IsHomogeneous (M+bars b)
    rw [← C_mul']
    simpa only [zero_add] using (isHomogeneous_C (Fin s) c).mul (hF b)

abbrev WaveCoord (s M : ℕ) := Pattern s × (Fin s → Fin (M+s+1))

def waveCoordinateExp {s M : ℕ} (u : Fin s → Fin (M+s+1)) : Index s :=
  Finsupp.equivFunOnFinite.symm (fun i=>(u i).val)

def waveDegreeRead (s M : ℕ) : actualWaveDegreeSpace s M →ₗ[ℂ] (WaveCoord s M→ℂ) :=
  LinearMap.pi fun z=>(lcoeff ℂ (waveCoordinateExp z.2)).comp
    ((LinearMap.proj z.1).comp (actualWaveDegreeSpace s M).subtype)

theorem bars_le_size (s : ℕ) (b : Pattern s) : bars b≤s := by
  unfold bars
  calc
    _ ≤ ∑ _ : Fin s,(1:ℕ) := Finset.sum_le_sum fun _ _=>by split_ifs <;> omega
    _ = _ := by simp

instance actualWaveDegreeSpace_finite (s M : ℕ) : FiniteDimensional ℂ (actualWaveDegreeSpace s M) := by
  apply FiniteDimensional.of_injective (waveDegreeRead s M)
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro F h
  apply Subtype.ext
  funext b
  ext m
  change coeff m (F.val b)=coeff m (0:P s)
  rw [coeff_zero]
  by_contra hm
  have hF : Degree M F.val := F.prop
  have hd := grade_sum (hF b) hm
  have hb := bars_le_size s b
  have hcap (i : Fin s) : m i<M+s+1 := by
    have hle : m i≤∑ j : Fin s,m j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    omega
  let z : WaveCoord s M := (b,fun i=>⟨m i,hcap i⟩)
  have he : waveCoordinateExp z.2=m := by ext i; rfl
  have hc := congrFun h z
  change coeff (waveCoordinateExp z.2) (F.val b)=0 at hc
  rw [he] at hc
  exact hm hc

end
end FQHEResearch.StaticD05
