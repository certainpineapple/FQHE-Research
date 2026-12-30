import FQHEResearch.JainA09Jet
import FQHEResearch.JainA09Budget

/-! Paper I, §27. At a minimal transverse degree one can use
either side of the partition to bound the cost of extra zeros. -/

open MvPolynomial
namespace FQHEResearch.JainA09Minimum
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA09Width
open FQHEResearch.JainA09Jet
open FQHEResearch.JainA09Budget

variable {N M r u j : ℕ} {S T : Finset (Fin (N+1))} {o : Fin (N+1)}

theorem complement_size (hs : S.card = j) : (Sᶜ).card + j = N+1 := by
  have hc := Finset.card_le_univ S
  rw [Finset.card_compl,Fintype.card_fin]
  rw [Fintype.card_fin] at hc
  omega

theorem first_failure (ho : o ∈ S) {f : P N} (h : f ∉ relativeIdeal o S u) :
    ∃ r < u, f ∈ relativeIdeal o S r ∧
      ∃ d, coeff d (centered o f) ≠ 0 ∧ order o S d = r := by
  rw [ideal_iff ho] at h
  push_neg at h
  obtain ⟨d,hd,hlt⟩ := h
  let E := (centered o f).support.image (order o S)
  have he : order o S d ∈ E := Finset.mem_image_of_mem _ (mem_support_iff.mpr hd)
  have hn : E.Nonempty := ⟨_,he⟩
  refine ⟨E.min' hn,lt_of_le_of_lt (Finset.min'_le _ _ he) hlt,?_,?_⟩
  · rw [ideal_iff ho]
    exact fun e he => Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_support_iff.mpr he))
  · obtain ⟨e,he,hd⟩ := Finset.mem_image.mp (E.min'_mem hn)
    exact ⟨e,mem_support_iff.mp he,hd⟩

theorem first_bounds (ho : o ∈ S) (f : FluxSpace N M)
    (hr : f.val ∈ relativeIdeal o S r)
    (hd : ∃ d, coeff d (centered o f.val) ≠ 0 ∧ order o S d = r)
    (hout : ∀ d, coeff d (centered o f.val) ≠ 0 → order o S d = r →
      ∀ i ∉ S, u ≤ order o (insert i S) d) :
    (Sᶜ).card*(u-r) + 2*r ≤ S.card*M ∧
      ∀ a, Band Sᶜ a ((Sᶜ).card*M) f.val → (Sᶜ).card*(u-r)+2*a ≤ (Sᶜ).card*M := by
  obtain ⟨d,h,he⟩ := hd
  have hb := jet_bounds ho (Finset.Subset.refl S) f ⟨d,h,he,he⟩
    (fun e hh hs _ => hout e hh hs)
  constructor
  · exact hb S r (fun _ hi => iff_of_true hi ho)
      (fun _ hi => iff_of_false (Finset.mem_compl.mp hi) (not_not.mpr ho))
      (relative_band ho f hr)
  · intro a
    exact hb Sᶜ a (fun _ hi => by simp [hi,ho])
      (fun _ hi => iff_of_true hi (by simpa using ho))

/-- Internal orders required only at the first six-body weight.
The hypotheses concern the actual coefficients with a movable center. -/
def SixJet (p : ℕ) (f : P N) : Prop :=
  ∀ S : Finset (Fin (N+1)), S.card = 6 → ∀ o ∈ S,
    ∀ d, coeff d (centered o f) ≠ 0 → 15*p+3 ≤ order o S d ∧
    (order o S d = 15*p+3 → ∀ T ⊆ S, o ∈ T →
      (T.card = 5 → 10*p+1 ≤ order o T d) ∧ (T.card = 4 → 6*p ≤ order o T d))

def AtLeast (j c : ℕ) (f : P N) : Prop :=
  ∀ S : Finset (Fin (N+1)), S.card = j → ∀ o ∈ S, f ∈ relativeIdeal o S c

end FQHEResearch.JainA09Minimum
