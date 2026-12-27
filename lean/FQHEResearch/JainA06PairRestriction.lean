import FQHEResearch.JainA06PairDegree

/-! §13. Below the four- and five-body thresholds a nonzero residual
survives two disjoint pair identifications. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02MaximalPairs JainA02CompactPairing JainA02CompactEq14
open JainA02Eq15Product JainA02GroupingShiftBridge JainA02FiveShiftFactors
open JainA02FirstPairPhysical JainA02FirstPairResidual JainA05PairMap
open JainA02RestrictionOrbit JainA02GlobalRaise

variable {n d k s : ℕ} {f : P n}

theorem paired_eq {ρ τ : Fin (n+1) → Fin k ⊕ Fin s} (h : SymPeak f d)
    (hp : Paired ρ) (hq : Paired τ) : rename ρ f = rename τ f := by
  apply symmetric_restriction_eq f h.sym
  rintro (i|j)
  · simpa only [Fintype.card_subtype,preFiber] using (hp.center i).trans (hq.center i).symm
  · simpa only [Fintype.card_subtype,preFiber] using (hp.single j).trans (hq.single j).symm

theorem two_pairs (h : SymPeak f d) (hn : f ≠ 0) (h3 : Clusters f 3 2)
    (hc : n = 3 ∧ d < 6 ∨ n = 4 ∧ d < 11) (hs : 4+s = n+1)
    {g : Fin (n+1) → Fin 2 ⊕ Fin s} (hg : Paired g) :
    rename g f ≠ 0 ∧ (Clusters f 4 6 → Eq14GroupedFactor 2 s ∣ rename g f) := by
  obtain ⟨ρ,hv,hr,hm⟩ := maximal_pairing_exists f hn
  have ht := pairing_count_total ρ hv
  rw [Fintype.card_fin] at ht
  have hk : pairCount ρ = 2 := by
    by_contra hne
    have h1 : pairCount ρ ≤ 1 := by omega
    have hd := maximal_dvd h h3 (Or.inl h1) hv rfl rfl hm
    have hp := compact_restriction_nonzero ρ hv _ _ rfl rfl f hr
    have hf := IsHomogeneous.rename_isHomogeneous (f:=compactMap ρ hv _ _ rfl rfl) h.grade
    obtain ⟨t,ht'⟩ := hd
    rw [ht'] at hp hf
    obtain ⟨m,he,_⟩ := homogeneous_division hf hp (pair_grade _ _)
    have hh : pairCount ρ = 0 ∧ singleCount ρ = 4 ∨
        pairCount ρ = 1 ∧ singleCount ρ = 2 ∨
        pairCount ρ = 0 ∧ singleCount ρ = 5 ∨
        pairCount ρ = 1 ∧ singleCount ρ = 3 := by omega
    rcases hh with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
      rw [a,b] at he <;> norm_num [pairDegree,Nat.choose] at he <;> omega
  have hj : singleCount ρ = s := by omega
  rw [paired_eq h hg (compact_paired ρ hv hk hj)]
  exact ⟨compact_restriction_nonzero ρ hv _ _ hk hj f hr,
    fun h4 => maximal_dvd h h3 (Or.inr h4) hv hk hj hm⟩

def pairFive : Fin 5 → Fin 2 ⊕ Fin 1 :=
  ![Sum.inl 0, Sum.inl 0, Sum.inl 1, Sum.inl 1, Sum.inr 0]

theorem pairFive_paired : Paired pairFive := by
  constructor <;> intro i <;> fin_cases i <;> decide

theorem five_form {f : P 4} (h : SymPeak f d) (hn : f ≠ 0) (hd : d < 11)
    (h3 : Clusters f 3 2) (h4 : Clusters f 4 6) :
    d = 10 ∧ rename pairFive f ≠ 0 ∧
    ∃ c : ℂ, rename pairFive f = Eq14GroupedFactor 2 1 * C c := by
  obtain ⟨hp,ha⟩ := two_pairs h hn h3 (Or.inr ⟨rfl,hd⟩) rfl pairFive_paired
  obtain ⟨t,ht⟩ := ha h4
  have hf := IsHomogeneous.rename_isHomogeneous (f:=pairFive) h.grade
  have hh := hp
  rw [ht] at hf hh
  obtain ⟨m,he,hm⟩ := homogeneous_division hf hh (pair_grade 2 1)
  have he' : d = 10 + m := he
  obtain ⟨c,rfl⟩ := homogeneous_constant (show IsHomogeneous t 0 by
    rwa [show m = 0 by omega] at hm)
  exact ⟨by omega,hp,c,ht⟩

end FQHEResearch.JainA06
