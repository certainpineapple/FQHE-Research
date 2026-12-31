import FQHEResearch.ChargedB09ProbeSwap
import FQHEResearch.ChargedB09Six

namespace FQHEResearch.ChargedB09

theorem synthesis_ordinary_probe (x : ExteriorHilbert 2 0) (e : Fin 8 → Fin 18) :
    pairing (liftRows (sparseExteriorVector 2 0 x)) (ordinary (electronicProbe e)) =
      MvPolynomial.coeff (chargedExponentVector (fun i => (e i).val))
        (exteriorSynthesis 2 0 x) := by
  rw [← synthesis_readout_coeff 2 0 (by decide) x e,pairing_sparseExteriorVector,pairing_sparseExteriorVector]
  apply Finset.sum_congr rfl
  intro S _
  rw [ordinary_readout_selected]
  rfl

theorem synthesis_single_probe (k : ℕ) (hk : 14+2*k≤22)
    (x : ExteriorHilbert k 1) (e : Fin 8 → Fin 18) :
    pairing (liftRows (sparseExteriorVector k 1 x)) (single k (electronicProbe e)) =
      MvPolynomial.coeff (chargedExponentVector (fun i => (e i).val))
        (exteriorSynthesis k 1 x) := by
  rw [← synthesis_readout_coeff k 1 hk x e,pairing_sparseExteriorVector,pairing_sparseExteriorVector]
  apply Finset.sum_congr rfl
  intro S _
  rw [single_readout_selected k _ (occupied_configWord_length S) (configWord_bound S.val) hk e]
  rfl

theorem synthesis_double_probe (x : ExteriorHilbert 2 2) (e : Fin 8 → Fin 18) :
    pairing (liftRows (sparseExteriorVector 2 2 x)) (double (electronicProbe e)) =
      MvPolynomial.coeff (chargedExponentVector (fun i => (e i).val))
        (exteriorSynthesis 2 2 x) := by
  rw [← synthesis_readout_coeff 2 2 (by decide) x e,pairing_sparseExteriorVector,pairing_sparseExteriorVector]
  apply Finset.sum_congr rfl
  intro S _
  rw [double_readout_selected _ (occupied_configWord_length S) (configWord_bound S.val) e]
  rfl

/-- Exact original probe metadata only: the eight stored exponents
must be valid physical chart powers. No rank or coefficient check. -/
def boundedProbe (p : Probe) : Prop :=
  p.1.length=4 ∧ p.2.length=4 ∧ ∀ a∈electronic p, a<18

theorem boundedProbe_powers {p : Probe} (hp : boundedProbe p) :
    ∀ i, Electronic.powers p i < 18 := by
  intro i
  have he : (electronic p).length=8 := by simp [electronic,hp.1,hp.2.1]
  apply hp.2.2
  rw [← Electronic.recover he]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

def probeExponents (p : Probe) (hp : boundedProbe p) : Fin 8 → Fin 18 :=
  fun i => ⟨Electronic.powers p i,boundedProbe_powers hp i⟩

theorem electronicProbe_exponents (p : Probe) (hp : boundedProbe p) :
    electronicProbe (probeExponents p hp) = p := by
  let e := probeExponents p hp
  have hidx : halfIndicesA.reverse++halfIndicesB = List.finRange 8 := by decide +kernel
  have he : electronic (electronicProbe e) = electronic p := by
    simp only [electronic,electronicProbe,Prod.fst,Prod.snd]
    rw [← List.map_reverse,← List.map_append,hidx]
    change (List.ofFn id).map (fun i => (e i).val) = _
    rw [List.map_ofFn]
    exact Electronic.recover (by simp [electronic,hp.1,hp.2.1])
  have hl : (electronicProbe e).1.reverse.length = p.1.reverse.length := by
    simp [electronicProbe,halfIndicesA,hp.1]
  obtain ⟨h₁,h₂⟩ := List.append_inj he hl
  apply Prod.ext
  · simpa only [List.reverse_reverse] using congrArg List.reverse h₁
  · exact h₂

theorem point_ordinary_synthesis (p : Probe) (hp : boundedProbe p) (x : ExteriorHilbert 2 0) :
    Electronic.point (exteriorSynthesis 2 0 x) p =
      pairing (liftRows (sparseExteriorVector 2 0 x)) (ordinary p) := by
  have he := synthesis_ordinary_probe x (probeExponents p hp)
  rw [electronicProbe_exponents p hp] at he
  exact he.symm

theorem point_single_synthesis (k : ℕ) (hk : 14+2*k≤22) (p : Probe) (hp : boundedProbe p)
    (x : ExteriorHilbert k 1) :
    Electronic.point (exteriorSynthesis k 1 x) p =
      pairing (liftRows (sparseExteriorVector k 1 x)) (single k p) := by
  have he := synthesis_single_probe k hk x (probeExponents p hp)
  rw [electronicProbe_exponents p hp] at he
  exact he.symm

theorem point_double_synthesis (p : Probe) (hp : boundedProbe p) (x : ExteriorHilbert 2 2) :
    Electronic.point (exteriorSynthesis 2 2 x) p =
      pairing (liftRows (sparseExteriorVector 2 2 x)) (double p) := by
  have he := synthesis_double_probe x (probeExponents p hp)
  rw [electronicProbe_exponents p hp] at he
  exact he.symm

end FQHEResearch.ChargedB09
