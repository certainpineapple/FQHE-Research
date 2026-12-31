import FQHEResearch.StaticD05FivePacketGeometry
import FQHEResearch.StaticD05Relative

/-! The actual internal polynomial of one labelled 3+2 partition.
It is the product of three triple differences and one pair difference,
all to the same power l = p-1 in the five-particle trial. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section

def fivePacketBase (A : Finset (Fin 5)) (l : ℕ) : P 5 :=
  ∏ e ∈ fiveInternal A, (X e.2 - X e.1)^l

private theorem relative_internal_product (S : Finset (Fin 5 × Fin 5)) (l : ℕ) :
    Relative 5 (S.card*l) (∏ e ∈ S, (X e.2 - X e.1 : P 5)^l) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Relative.const (n := 5) 1)
  | @insert e S he ih =>
    rw [Finset.card_insert_of_not_mem he,Finset.prod_insert he,Nat.add_mul,one_mul]
    simpa only [Nat.add_comm] using (relative_difference_pow e.1 e.2 l).mul ih

theorem five_packet_base_relative {A : Finset (Fin 5)} (hA : A.card = 3) (l : ℕ) :
    Relative 5 (4*l) (fivePacketBase A l) := by
  unfold fivePacketBase
  simpa only [five_internal_card A hA] using relative_internal_product (fiveInternal A) l

theorem five_packet_base_nonzero (A : Finset (Fin 5)) (l : ℕ) :
    fivePacketBase A l ≠ 0 := by
  classical
  letI : NoZeroDivisors (P 5) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 5
  unfold fivePacketBase
  apply Finset.prod_ne_zero_iff.mpr
  intro e he
  have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2.1
  apply pow_ne_zero
  exact sub_ne_zero.mpr (fun h => hlt.ne (MvPolynomial.X_injective h.symm))

theorem five_packet_base_dvd {A : Finset (Fin 5)} {e : Fin 5 × Fin 5}
    (he : e ∈ fiveInternal A) (l : ℕ) :
    (X e.2 - X e.1 : P 5)^l ∣ fivePacketBase A l := by
  exact Finset.dvd_prod_of_mem (fun e : Fin 5 × Fin 5 => (X e.2-X e.1 : P 5)^l) he

end
end FQHEResearch.StaticD05
