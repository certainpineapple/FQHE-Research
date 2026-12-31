import FQHEResearch.StaticD04ExactPhysicalLocalDeltas
import FQHEResearch.StaticD04AllOrderSignedEnergy
import FQHEResearch.StaticD04FiveAllConnected
import FQHEResearch.StaticD03TKPermutations

/-! Identify the exact normalized local chart constants with the
actual five-packet optimization problems. No different choice of
local lift domain, normalization, or exchange condition. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem local_energy_trimer (p : ℕ) (F : Wave 3) :
    localEnergy p F=∑ k,tripleEdge p k F := by
  let e : Fin 3 ≃ StaticD01.Pair 3 := Equiv.ofBijective TK.edge₃ TK.edge₃_bij
  unfold localEnergy
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _=>?_
  fin_cases k <;> rfl

theorem local_trimer_relative_minimum (l : ℕ) :
    minimum (localEnergy (l+1)) (relativeLocalLifts l (3*l) (normalizedTriple l))=
      trimer (l+1) (3*l) (normalizedTriple l) := by
  have hr : Relative 3 (3*l) (normalizedTriple l) := normalized_triple_relative l
  let S := Lifts (3*l) (normalizedTriple l)
  let T := relativeLocalLifts l (3*l) (normalizedTriple l)
  let q : Wave 3→ℝ := localEnergy (l+1)
  have hS : S.Nonempty := ⟨_,lowest_mem hr⟩
  have hproj (F : Wave 3) (hF : F∈S) : signedWaveAverage (l+1) F∈T := by
    refine ⟨signed_wave_average_lifts (l+1) hF ?_,?_⟩
    · simpa using normalized_triple_character (l+1)
    · simpa using signed_wave_average_statistics (l+1) F
  have hT : T.Nonempty := ⟨_,hproj _ (lowest_mem hr)⟩
  have heq : trimer (l+1) (3*l) (normalizedTriple l)=minimum q S := by
    unfold trimer q S
    rw [show localEnergy (l+1)=(fun F : Wave 3=>∑ k,tripleEdge (l+1) k F) from
      funext (local_energy_trimer (l+1))]
  rw [heq]
  apply le_antisymm
  · apply le_minimum hS
    intro F hF
    exact (minimum_le (fun G _=>local_energy_nonneg _ G) (hproj F hF)).trans
      (by simpa only [q,local_energy_trimer] using signed_all_average_trimer_le (p:=l+1) F)
  · apply le_minimum hT
    intro F hF
    exact minimum_le (fun G _=>local_energy_nonneg _ G) hF.1

theorem cluster_exponent_flip_eq {a b s : ℕ} (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Index a) (v : Index b) :
    clusterExponent (flipClusterEquiv r) v u=clusterExponent r u v := by
  ext k
  obtain ⟨z,rfl⟩ := r.surjective k
  cases z with
  | inl k =>
    change clusterExponent (flipClusterEquiv r) v u (clusterRight (flipClusterEquiv r) k)=
      clusterExponent r u v (clusterLeft r k)
    exact (clusterExponent_right (flipClusterEquiv r) v u k).trans (clusterExponent_left r u v k).symm
  | inr k =>
    change clusterExponent (flipClusterEquiv r) v u (clusterLeft (flipClusterEquiv r) k)=
      clusterExponent r u v (clusterRight r k)
    exact (clusterExponent_left (flipClusterEquiv r) v u k).trans (clusterExponent_right r u v k).symm

theorem joint_relative_lifts_degree {a b s l d e : ℕ}
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) {f : P s} {F : Wave s}
    (hF : F∈jointRelativeLifts r l d e f) : Degree (d+e) F := by
  intro z m hm
  obtain ⟨⟨u,v⟩,rfl⟩ := (clusterExponentEquiv r).surjective m
  change coeff (clusterExponent r u v) (F z)≠0 at hm
  let w := z∘clusterLeft r
  let k := z∘clusterRight r
  have hz : clusterPattern r w k=z := by
    apply cluster_pattern_ext r
    · funext i; exact clusterPattern_left r _ _ i
    · funext j; exact clusterPattern_right r _ _ j
  have hz' : clusterPattern (flipClusterEquiv r) k w=z := by
    apply cluster_pattern_ext (flipClusterEquiv r)
    · funext i; exact clusterPattern_left _ _ _ i
    · funext j; exact clusterPattern_right _ _ _ j
  have hL : coeff u (clusterSliceWave r v k F w)≠0 := by
    simpa [clusterSliceWave,cluster_right_slice_coeff,hz] using hm
  have hR : coeff v (clusterSliceWave (flipClusterEquiv r) u w F k)≠0 := by
    simpa [clusterSliceWave,cluster_right_slice_coeff,hz',cluster_exponent_flip_eq] using hm
  have hu := grade_sum ((hF.2.1 v k).2 w).grade hL
  have hv := grade_sum ((hF.2.2 u w).2 k).grade hR
  have hb := bars_cluster_split r z
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  simp only [Pi.one_apply,nsmul_eq_mul,mul_one]
  change (∑ i,clusterExponent r u v i)=d+e+bars z
  rw [cluster_exponent_grade]
  dsimp [w,k] at hu hv
  omega

theorem joint_physical_five_energy (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) :
    jointPhysicalEnergy r p F=jointNorthEnergy p r F+jointSouthEnergy p r F := by
  let e : Fin 3 ≃ StaticD01.Pair 3 := Equiv.ofBijective TK.edge₃ TK.edge₃_bij
  let f : Fin 1 ≃ StaticD01.Pair 2 := Equiv.ofBijective TK.edge₂ TK.edge₂_bij
  have hL : (∑ q : StaticD01.Pair 3,contact (clusterLeft r q.val.1) (clusterLeft r q.val.2) p F)=
      jointNorthEnergy p r F := by
    unfold jointNorthEnergy
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _=>?_
    fin_cases k <;> rfl
  have hR : (∑ q : StaticD01.Pair 2,contact (clusterRight r q.val.1) (clusterRight r q.val.2) p F)=
      jointSouthEnergy p r F := by
    unfold jointSouthEnergy
    rw [← Equiv.sum_comp f,Fin.sum_univ_one] <;> rfl
  rw [jointPhysicalEnergy,hL,hR]

end
end FQHEResearch.StaticD05.ChartBinding
