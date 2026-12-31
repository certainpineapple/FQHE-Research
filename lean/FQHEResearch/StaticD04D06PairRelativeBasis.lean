import FQHEResearch.StaticD04D06PairRelativeBasisBase

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

private theorem d06_pair_basis_swap {p d : ℕ} (h : d%2=(p-1)%2)
    (z : StaticD06.C3) (b : Pattern 2) :
    rename (Equiv.swap (0:Fin 2) 1) (d06PairBasisWave d z b)=
      (-1:P 2)^(p-1)*d06PairBasisWave d z (b∘Equiv.swap 0 1) := by
  have hδ : rename (Equiv.swap (0:Fin 2) 1) delta=-delta := by
    simp [delta,JainDifferencePrime.difference,rename_X]
  have hsign : (-1:P 2)^d=(-1:P 2)^(p-1) := by
    rw [← Nat.mod_add_div d 2,← Nat.mod_add_div (p-1) 2,pow_add,pow_add,h]
    simp [pow_mul]
  have hb : bars (b∘Equiv.swap (0:Fin 2) 1)=bars b := by
    simp only [bars,Fin.sum_univ_two,Function.comp_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact add_comm _ _
  have hspin : C (StaticD06.insertSpin z (b 1,b 0)) =
      (C (StaticD06.insertSpin z (b 0,b 1)):P 2)*(-1:P 2)^(bars b) := by
    cases h0 : b 0 <;> cases h1 : b 1 <;>
      simp only [bars,Fin.sum_univ_two,h0,h1] <;> norm_num [StaticD06.insertSpin]
  have hpow : (-delta)^(d+bars b) =
      (-1:P 2)^(p-1)*(-1:P 2)^(bars b)*delta^(d+bars b) := by
    rw [show -delta=(-1:P 2)*delta by simp,mul_pow]
    rw [pow_add (-1:P 2),hsign]
  simp only [d06PairBasisWave,map_mul,map_pow,rename_C,hδ,
    Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,hb]
  rw [hpow,hspin]
  ring

theorem d06_pair_basis_stats {p d : ℕ} (h : d%2=(p-1)%2) (z : StaticD06.C3) :
    Statistics (p-1) (d06PairBasisWave d z) := by
  intro i j hne b
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · exact d06_pair_basis_swap h z b
  · rw [Equiv.swap_comm]
    exact d06_pair_basis_swap h z b
  · exact (hne rfl).elim

end
end FQHEResearch.StaticD05.ChartBinding
