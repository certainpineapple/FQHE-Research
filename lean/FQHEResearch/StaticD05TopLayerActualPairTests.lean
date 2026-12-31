import FQHEResearch.StaticD05ActualCenterDivisibility
import FQHEResearch.StaticD05ZeroContactActiveRow

/-! Actual zero-contact tests after higher cyclotron patterns have
vanished. The equal/mixed parity restores the missing order, so no
stronger contact conditions are imposed on arbitrary lifts. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial JainDifferencePrime
noncomputable section

theorem actual_hol_zero_dvd {n p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin (n+1)} (hne : i≠j) {f : P (n+1)}
    (hpar : rename (Equiv.swap i j) f=(-1:P (n+1))^(p-1)*f)
    (hz : pairCenterRead i j (pairJetDerive p i j f)=0) :
    difference i j ^ p∣f := by
  rcases hp with rfl|rfl
  · change centerHom i j f=0 at hz
    simpa only [pow_one,difference] using (actual_center_zero_iff hne f).mp hz
  · have ha : rename (Equiv.swap i j) f= -f := by simpa using hpar
    have h₀ : centerHom i j f=0 := (actual_center_zero_iff hne f).mpr
      (JainDifferenceParity.alternating_difference_dvd i j hne f ha)
    change centerHom i j (pairDiff i j f)=0 at hz
    simpa only [difference] using actual_center_first_two_dvd hne h₀ hz

variable {s : ℕ}

theorem zero_contact_ground_higher_zero {p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin s} (hne : i≠j) {F : Wave s} (hz : contact i j p F=0)
    (b : Pattern s) (hi : b i=false) (hj : b j=false)
    (h01 : F (setPair i j b false true)=0) (h10 : F (setPair i j b true false)=0)
    (h11 : F (setPair i j b true true)=0) :
    pairCenterRead i j (pairJetDerive p i j (F (setPair i j b false false)))=0 := by
  have H := zero_contact_active_row hp hne hz b hi hj 0 (.inl (by decide))
  simpa [actualPairRow,pairGround,pairMix,pairDouble,h01,h10,h11] using H

theorem zero_contact_double_hol {p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin s} (hne : i≠j) {F : Wave s} (hz : contact i j p F=0)
    (b : Pattern s) (hi : b i=false) (hj : b j=false) :
    pairCenterRead i j (pairJetDerive p i j (F (setPair i j b true true)))=0 := by
  simpa [actualPairRow,pairDouble] using
    zero_contact_active_row hp hne hz b hi hj 2 (.inl (by decide))

theorem zero_contact_mixed_hol {p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin s} (hne : i≠j) {F : Wave s} (hz : contact i j p F=0)
    (b : Pattern s) (hi : b i=false) (hj : b j=false) :
    pairCenterRead i j (pairJetDerive p i j
      (F (setPair i j b false true)+F (setPair i j b true false)))=0 := by
  simpa [actualPairRow,pairPlus] using
    zero_contact_active_row hp hne hz b hi hj 1 (.inl (by decide))

theorem zero_contact_mixed_anti_higher_zero {i j : Fin s} (hne : i≠j)
    {F : Wave s} (hz : contact i j 2 F=0)
    (b : Pattern s) (hi : b i=false) (hj : b j=false)
    (h11 : F (setPair i j b true true)=0) :
    pairCenterRead i j (F (setPair i j b false true)-F (setPair i j b true false))=0 := by
  simpa [actualPairRow,pairAnti,pairMix,pairDouble,h11] using
    zero_contact_active_row (.inr rfl) hne hz b hi hj 3 (.inr rfl)

end
end FQHEResearch.StaticD05
