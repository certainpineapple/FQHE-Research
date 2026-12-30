import FQHEResearch.ChargedC01Short
import FQHEResearch.ChargedC01Kernel

/-! Paper II, (B.44), in the actual capped polynomial space
and in the common physical nullspace. -/

namespace FQHEResearch.ChargedC01
open ManyHoles JainA02FluxBasis JainA02RelativeIdeal JainA05LocalRows JainA06

def distinctCount (s h : ℕ) :=
  ∑ r ∈ Finset.range (h+1), s.choose r * (N s h+h-2*r).choose (h-r)

theorem count_labels (s h : ℕ) {S : Finset ℂ} (hc : S.card = s) :
    Fintype.card (Label S (q s h) (mu s h) h) = distinctCount s h := by
  rw [label_card,distinctCount,hc]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' : r ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have he : 2*(mu s h-r+2) = N s h+h-2*r := by unfold N q mu; omega
  have hb : q s h+1-r = N s h+h-2*r-(h-r) := by unfold N q; omega
  rw [he,hb,Nat.choose_symm (by unfold N q; omega : h-r ≤ N s h+h-2*r)]

theorem family_bound {I : Type} [Fintype I] {n F p : ℕ} {v : I → P n}
    (hi : LinearIndependent ℂ v)
    (hv : ∀ i, v i ∈ (U n p ⊓ FluxSpace n F : Submodule ℂ (P n))) :
    Fintype.card I ≤ Module.finrank ℂ (U n p ⊓ FluxSpace n F : Submodule ℂ (P n)) := by
  let V := U n p ⊓ FluxSpace n F
  letI : FiniteDimensional ℂ (FluxSpace n F) := (fluxCoeffEquiv n F).symm.finiteDimensional
  letI : FiniteDimensional ℂ V :=
    Submodule.finiteDimensional_of_le (S₂:=FluxSpace n F) inf_le_right
  let w : I → V := fun i => ⟨v i,hv i⟩
  have hw : LinearIndependent ℂ w := LinearIndependent.of_comp V.subtype hi
  exact hw.fintype_card_le_finrank

theorem W_bound (s h : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    distinctCount s h ≤ Module.finrank ℂ (W s h p) := by
  obtain ⟨S,hc,hs⟩ := enough_poles s
  have hm : mu s h + S.card + 4 ≤ q s h + 1 := by unfold mu q; omega
  obtain ⟨v,hi,hv⟩ := short_family hp hm (by unfold mu; omega : h ≤ mu s h) hs
  rw [← count_labels s h hc]
  exact family_bound hi fun i => (hv i).1

theorem common_bound (s h : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {I : Type} (L : I → Term (flux s h p)) (had : ∀ i, Admissible hp (L i).dir) :
    distinctCount s h ≤ Module.finrank ℂ (common L (q s h) p) :=
  (W_bound s h hp).trans (common_finrank L hp had)

end FQHEResearch.ChargedC01
