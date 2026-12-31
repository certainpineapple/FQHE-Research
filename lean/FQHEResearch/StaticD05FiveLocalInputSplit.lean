import FQHEResearch.StaticD05FivePacketBaseSplit

/-! Normalized actual triple and dimer guiding inputs. Their product,
with the explicit shuffle phase, is the fixed five-packet base. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def normalizedTriple (l : ℕ) : P 3 := C ((‖StaticD03.Plane.vandermonde^l‖⁻¹:ℝ):ℂ)*StaticD03.Plane.vandermonde^l
def normalizedDimer (l : ℕ) : P 2 := C ((‖delta^l‖⁻¹:ℝ):ℂ)*delta^l

theorem normalized_triple_relative (l : ℕ) : Relative 3 (3*l) (normalizedTriple l) := by
  have h := ((relative_difference_pow (0:Fin 3) 1 l).mul
    (relative_difference_pow (0:Fin 3) 2 l)).mul
      (relative_difference_pow (1:Fin 3) 2 l)
  have h' : Relative 3 (3*l) (StaticD03.Plane.vandermonde^l) := by
    simpa [StaticD03.Plane.vandermonde,Fin.prod_univ_three,factor,edge,JainDifferencePrime.difference,mul_pow,
      show l+l+l=3*l by omega] using h
  exact h'.scale _

theorem normalized_dimer_relative (l : ℕ) : Relative 2 l (normalizedDimer l) :=
  (relative_difference_pow 0 1 l).scale _

theorem normalized_triple_norm (l : ℕ) : ‖normalizedTriple l‖=1 := by
  rw [normalizedTriple,C_mul',norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (vandermonde_ne l))

theorem normalized_dimer_norm (l : ℕ) : ‖normalizedDimer l‖=1 := by
  letI : NoZeroDivisors (P 2) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 2
  rw [normalizedDimer,C_mul',norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (pow_ne_zero _ delta_ne))

theorem five_local_input_split (A : Finset (Fin 5)) (hA : A.card=3) (l : ℕ) :
    fiveLocalInput A l =
      rename (clusterLeft (fivePartitionEquiv A hA))
        (C (fiveShuffle A^l)*normalizedTriple l) *
      rename (clusterRight (fivePartitionEquiv A hA)) (normalizedDimer l) := by
  have hn : ‖fivePacketBase A l‖ = ‖StaticD03.Plane.vandermonde^l‖*‖delta^l‖ := by
    rw [five_packet_base_split A hA]
    exact Sector.cluster_tensor_norm _ _ _
  unfold fiveLocalInput fiveSignedBase normalizedTriple normalizedDimer
  rw [hn,five_packet_base_split A hA,mul_inv_rev,Complex.ofReal_mul,map_mul]
  simp only [map_mul,rename_C]
  ring

end
end FQHEResearch.StaticD05
