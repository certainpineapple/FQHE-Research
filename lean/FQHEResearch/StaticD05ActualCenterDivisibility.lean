import FQHEResearch.StaticD05ReverseClusterSliceCenter
import FQHEResearch.StaticD05PairShift
import FQHEResearch.StaticD04SlotWindowTail
import FQHEResearch.StaticD05PairCenterChart

/-! Exact inverse readout for the first two relative coefficients:
the actual orthonormal center evaluation annihilates precisely
multiples of the pair line. Its relative derivative tests the next
power. This is the missing strict trimer-kernel bridge. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

theorem actual_center_line_zero {i j : Fin s} (hne : i≠j) :
    centerHom i j (X j-X i)=0 := by
  rw [map_sub,centerHom_Xj hne,centerHom_Xi hne,sub_self]

theorem actual_center_zero_iff {i j : Fin s} (hne : i≠j) (f : P s) :
    centerHom i j f=0 ↔ (X j-X i)∣f := by
  constructor
  · intro hz
    change zeroSlot j (pairChart i j f)=0 at hz
    obtain ⟨g,hg⟩ := slot_window_tail_dvd j 0 (pairChart i j f)
    rw [← zero_slot_eq_window,hz,sub_zero,zero_add,pow_one] at hg
    have h := congrArg (pairChartInv i j) hg
    rw [pair_chart_left_inverse hne,map_mul,pair_chart_inv_Xj hne,mul_assoc,
      mul_left_comm] at h
    exact ⟨C (pairRoot:ℂ)*pairChartInv i j g,h⟩
  · rintro ⟨g,rfl⟩
    rw [map_mul,actual_center_line_zero hne,zero_mul]

theorem pair_diff_line_product {i j : Fin s} (hne : i≠j) (g : P s) :
    pairDiff i j ((X j-X i)*g)=2*g+(X j-X i)*pairDiff i j g := by
  simp [pair_diff_apply,pderiv_mul,pderiv_X,Pi.single_apply,hne,hne.symm] <;> ring

theorem actual_center_first_two_dvd {i j : Fin s} (hne : i≠j) {f : P s}
    (h₀ : centerHom i j f=0) (h₁ : centerHom i j (pairDiff i j f)=0) :
    (X j-X i)^2∣f := by
  letI : NoZeroDivisors (P s) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ s
  obtain ⟨g,hg⟩ := (actual_center_zero_iff hne f).mp h₀
  rw [hg,pair_diff_line_product hne,map_add,map_mul,map_ofNat,map_mul,
    actual_center_line_zero hne,zero_mul,add_zero] at h₁
  have ht : (2:P s)≠0 := by
    intro h
    have hc : (2:ℂ)=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (MvPolynomial.constantCoeff : P s→+*ℂ) h
    norm_num at hc
  have hz : centerHom i j g=0 := (mul_eq_zero.mp h₁).resolve_left ht
  obtain ⟨u,hu⟩ := (actual_center_zero_iff hne g).mp hz
  refine ⟨u,?_⟩
  rw [hg,hu,pow_two,mul_assoc]

end
end FQHEResearch.StaticD05
