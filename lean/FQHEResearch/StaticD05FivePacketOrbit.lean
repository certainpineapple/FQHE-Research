import FQHEResearch.StaticD05FivePacketSigned

/-! The ten labelled partition packets, with the shuffle sign raised
to the internal Vandermonde power, form a physical five-particle
wave. Nonvanishing of the sum is deliberately not assumed. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section

def fivePacketOrbit (l n : ℕ) : P 5 :=
  ∑ A ∈ fivePartitions, fiveSignedPacket A l n

private theorem five_partition_relabel (σ : Equiv.Perm (Fin 5))
    (A : Finset (Fin 5)) (hA : A ∈ fivePartitions) :
    fiveRelabel σ A ∈ fivePartitions := by
  have hc : A.card = 3 := (Finset.mem_filter.mp hA).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(five_relabel_card σ A).trans hc⟩

theorem five_packet_orbit_swap (l n : ℕ) {i j : Fin 5} (hne : i ≠ j) :
    rename (Equiv.swap i j) (fivePacketOrbit l n) =
      (-1 : P 5)^l * fivePacketOrbit l n := by
  let σ := Equiv.swap i j
  unfold fivePacketOrbit
  rw [map_sum,Finset.mul_sum]
  change (∑ A ∈ fivePartitions, rename σ (fiveSignedPacket A l n)) =
    ∑ A ∈ fivePartitions, (-1 : P 5)^l * fiveSignedPacket A l n
  apply Finset.sum_nbij' (fiveRelabel σ) (fiveRelabel σ.symm)
  · exact five_partition_relabel σ
  · exact five_partition_relabel σ.symm
  · intro A hA
    exact five_relabel_inverse σ A
  · intro A hA
    simpa only [Equiv.symm_symm] using five_relabel_inverse σ.symm A
  · intro A hA
    exact five_signed_packet_swap A l n hne

private theorem relative_packet_sum (l n : ℕ) (S : Finset (Finset (Fin 5)))
    (hS : ∀ A ∈ S, A.card = 3) :
    Relative 5 (n+4*l) (∑ A ∈ S, fiveSignedPacket A l n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Relative.zero (n := 5) (n+4*l))
  | @insert A S hA ih =>
    rw [Finset.sum_insert hA]
    exact (five_signed_packet_relative (hS A (Finset.mem_insert_self A S)) l n).add
      (ih (fun B hB => hS B (Finset.mem_insert_of_mem hB)))

theorem five_packet_orbit_relative (l n : ℕ) :
    Relative 5 (n+4*l) (fivePacketOrbit l n) :=
  relative_packet_sum l n fivePartitions (fun A hA => (Finset.mem_filter.mp hA).2)

theorem five_packet_orbit_physical (p n : ℕ) :
    Physical p (fivePacketOrbit (p-1) n) :=
  fun i j hne => five_packet_orbit_swap (p-1) n hne

def fivePacketAverage (p n : ℕ) : P 5 :=
  C (1/10 : ℂ) * fivePacketOrbit (p-1) n

theorem five_packet_average_relative (p n : ℕ) :
    Relative 5 (n+4*(p-1)) (fivePacketAverage p n) :=
  (five_packet_orbit_relative (p-1) n).scale _

theorem five_packet_average_physical (p n : ℕ) :
    Physical p (fivePacketAverage p n) := by
  intro i j hne
  rw [fivePacketAverage,map_mul,rename_C,five_packet_orbit_swap _ _ hne]
  ring

end
end FQHEResearch.StaticD05
