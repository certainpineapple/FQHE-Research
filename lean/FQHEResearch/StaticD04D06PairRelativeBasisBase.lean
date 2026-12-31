import FQHEResearch.StaticD04AllOrderContactGram
import FQHEResearch.StaticD05ActualJointSliceSpace
import FQHEResearch.StaticD05FiveLocalInputSplit
import FQHEResearch.StaticD04PurePowerNorm
import FQHEResearch.StaticD03Dimer
import FQHEResearch.StaticD03Parity
import FQHEResearch.StaticD05Relative
import FQHEResearch.StaticD06SpinRows

/-! Exact relative two-particle basis in the raw difference-power
coordinates of the actual D06 spin Gram matrix. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem relative_two_span {d : ℕ} {f : P 2} (hf : Relative 2 d f) :
    ∃ c : ℂ,f=C c*delta^d := by
  induction hf with
  | const a => exact ⟨a,by simp⟩
  | zero m => exact ⟨0,by simp⟩
  | add ha hb ihA ihB =>
    obtain ⟨a,rfl⟩:=ihA
    obtain ⟨b,rfl⟩:=ihB
    exact ⟨a+b,by rw [map_add,add_mul]⟩
  | step i j hf ih =>
    obtain ⟨c,rfl⟩:=ih
    fin_cases i <;> fin_cases j
    · exact ⟨0,by simp⟩
    · exact ⟨c,by simp [delta,JainDifferencePrime.difference,pow_succ]; ring⟩
    · exact ⟨-c,by simp [delta,JainDifferencePrime.difference,pow_succ]; ring⟩
    · exact ⟨0,by simp⟩

theorem delta_power_norm_sq (d : ℕ) : ‖delta^d‖^2=(d.factorial:ℝ)*2^d := by
  let v : Axis 2 := ![-1,1]
  have hv : linear v=delta := by
    simp [v,linear,Fin.sum_univ_two,delta,JainDifferencePrime.difference]
    ring
  have hdot : dot v v=2 := by norm_num [dot,v,Fin.sum_univ_two]
  rw [← hv,pure_power_norm_sq,hdot]

def d06PairBasisWave (d : ℕ) (z : StaticD06.C3) : Wave 2 :=
  fun b=> C (StaticD06.insertSpin z (b 0,b 1))*delta^(d+bars b)

theorem d06_pair_basis_relative (d : ℕ) (z : StaticD06.C3) (b : Pattern 2) :
    Relative 2 (d+bars b) (d06PairBasisWave d z b) := by
  exact (relative_difference_pow (0:Fin 2) 1 _).scale _

theorem d06_pair_basis_lowest (d : ℕ) (z : StaticD06.C3) :
    d06PairBasisWave d z (fun _=>false)=C (z 0)*delta^d := by
  simp [d06PairBasisWave,StaticD06.insertSpin,bars,Fin.sum_univ_two]

end
end FQHEResearch.StaticD05.ChartBinding
