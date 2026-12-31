import FQHEResearch.StaticD05NearProductJointEnergy
import FQHEResearch.StaticD05FiveOrbitNearPacketExtraction

/-! The physical packet has exactly the canonical local product up to
the existing unit shuffle phase. Removing that phase from any
occupied tail preserves all contact energies and lowest distance. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem five_local_input_phase (A : Finset (Fin 5)) (hA : A.card=3) (p : ℕ) :
    fiveLocalInput A (p-1)=fiveShuffle A^(p-1) • jointLocalInput p (fivePartitionEquiv A hA) := by
  rw [five_local_input_split A hA]
  unfold jointLocalInput
  rw [C_mul',map_smul,smul_mul_assoc]

theorem five_phase_degrees (A : Finset (Fin 5)) (p : ℕ) {F : Wave 5}
    (hF : Degree (4*(p-1)) F) :
    Degree (4*(p-1)) ((fiveShuffle A^(p-1))⁻¹ • F) :=
  (actualWaveDegreeSpace 5 (4*(p-1))).smul_mem _ hF

theorem five_phase_distance (A : Finset (Fin 5)) (hA : A.card=3) (p : ℕ) (F : Wave 5) :
    ‖((fiveShuffle A^(p-1))⁻¹ • F) (fun _=>false)-jointLocalInput p (fivePartitionEquiv A hA)‖ =
      ‖F (fun _=>false)-fiveLocalInput A (p-1)‖ := by
  let c := fiveShuffle A^(p-1)
  have hc : ‖c‖=1 := by simp [c,norm_pow,five_shuffle_norm]
  have hne : c≠0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hphase : fiveLocalInput A (p-1)=c • jointLocalInput p (fivePartitionEquiv A hA) :=
    five_local_input_phase A hA p
  change ‖c⁻¹ • F (fun _=>false)-jointLocalInput p (fivePartitionEquiv A hA)‖=_
  have H : c⁻¹ • (F (fun _=>false)-fiveLocalInput A (p-1))=
      c⁻¹ • F (fun _=>false)-jointLocalInput p (fivePartitionEquiv A hA) := by
    rw [smul_sub,hphase,smul_smul,inv_mul_cancel₀ hne,one_smul]
  rw [← H,norm_smul,norm_inv,hc,inv_one,one_mul]

theorem five_phase_contact (A : Finset (Fin 5)) {p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin 5} (hne : i≠j) (F : Wave 5) :
    contact i j p ((fiveShuffle A^(p-1))⁻¹ • F)=contact i j p F := by
  rw [actual_contact_smul hp hne]
  simp [norm_inv,norm_pow,five_shuffle_norm]

theorem five_phase_joint_north (A : Finset (Fin 5)) (hA : A.card=3)
    {p : ℕ} (hp : p=1 ∨ p=2) (F : Wave 5) :
    jointNorthEnergy p (fivePartitionEquiv A hA) ((fiveShuffle A^(p-1))⁻¹ • F)=
      jointNorthEnergy p (fivePartitionEquiv A hA) F := by
  unfold jointNorthEnergy
  apply Finset.sum_congr rfl
  intro k hk
  have hi : Function.Injective (clusterLeft (fivePartitionEquiv A hA)) :=
    (fivePartitionEquiv A hA).injective.comp Sum.inl_injective
  exact five_phase_contact A hp (fun h=>edge_ne k (hi h)) F

theorem five_phase_joint_south (A : Finset (Fin 5)) (hA : A.card=3)
    {p : ℕ} (hp : p=1 ∨ p=2) (F : Wave 5) :
    jointSouthEnergy p (fivePartitionEquiv A hA) ((fiveShuffle A^(p-1))⁻¹ • F)=
      jointSouthEnergy p (fivePartitionEquiv A hA) F := by
  have hi : Function.Injective (clusterRight (fivePartitionEquiv A hA)) :=
    (fivePartitionEquiv A hA).injective.comp Sum.inr_injective
  exact five_phase_contact A hp (fun h=>(by decide : (0:Fin 2)≠1) (hi h)) F

end
end FQHEResearch.StaticD05
