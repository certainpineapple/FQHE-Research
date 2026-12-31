import FQHEResearch.StaticD05FivePacketOverlap
import FQHEResearch.StaticD05FivePacketOrbit
import FQHEResearch.StaticD05Gram

/-! The actual ten signed packets have a nonzero sum as soon as
the existing off-diagonal envelope is small enough. The bound uses
the already-proved (slightly coarser) complex Gram estimate. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial StaticD07
open scoped StaticD04 InnerProductSpace
noncomputable section

theorem five_packet_orbit_gram {l n : ℕ} (hn : 4*l ≤ n) :
    |‖fivePacketOrbit l n‖^2 - 10| ≤ 100 * eta (2/3 : ℝ) (4*l) n := by
  classical
  let v : ↥fivePartitions → P 5 := fun A => fiveSignedPacket A.val l n
  have hc (A : ↥fivePartitions) : A.val.card = 3 := (Finset.mem_filter.mp A.prop).2
  have hu (A : ↥fivePartitions) : ‖v A‖ = 1 := five_signed_packet_norm (hc A) l n
  have hcard : Fintype.card ↥fivePartitions = 10 :=
    (Fintype.card_coe fivePartitions).trans five_partition_card
  have hs : Four.Separated (eta (2/3 : ℝ) (4*l) n) v := by
    intro A B hne
    have hne' : A.val ≠ B.val := fun h => hne (Subtype.ext h)
    simpa only [hu, mul_one] using five_signed_packet_overlap (hc A) (hc B) hne' hn
  have hm : Four.mass v = 10 := by
    unfold Four.mass
    simp only [hu,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard] <;> norm_num
  have ho : (∑ A : ↥fivePartitions, v A) = fivePacketOrbit l n := by
    unfold fivePacketOrbit
    exact (Finset.sum_subtype fivePartitions (by simp) (fun A => fiveSignedPacket A l n)).symm
  have h := Four.gram_error (v := v) (eta_nonneg (by norm_num : (0:ℝ) ≤ 2/3)) hs
  rw [ho,hm,hcard] at h
  calc
    _ ≤ (10:ℝ) * eta (2/3 : ℝ) (4*l) n * 10 := h
    _ = _ := by ring

theorem five_packet_orbit_lower {l n : ℕ} (hn : 4*l ≤ n)
    (hsmall : eta (2/3 : ℝ) (4*l) n ≤ 1/20) :
    5 ≤ ‖fivePacketOrbit l n‖^2 := by
  have h := (abs_le.mp (five_packet_orbit_gram hn)).1
  linarith

theorem five_packet_orbit_nonzero {l n : ℕ} (hn : 4*l ≤ n)
    (hsmall : eta (2/3 : ℝ) (4*l) n ≤ 1/20) :
    fivePacketOrbit l n ≠ 0 := by
  intro h
  have hl := five_packet_orbit_lower hn hsmall
  rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hl
  norm_num at hl

end
end FQHEResearch.StaticD05
