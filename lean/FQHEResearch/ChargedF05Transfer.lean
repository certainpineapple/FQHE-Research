import FQHEResearch.ChargedF05Stabilize
import FQHEResearch.ChargedF05Cap
import FQHEResearch.ChargedF05Scale

/-! W.6–8 with the window and shell bounds made explicit.
A test on a deleted particle uses the (m−1)-sector of exactly the
same interaction, for arbitrary nonzero orbital normalizations. -/

open MvPolynomial
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows JainA08Occupation

variable {p k ℓ n b : ℕ}

theorem schmidt_stable (hp : 2 ≤ p) (he : Even p) (hk : shellSize p ℓ ≤ k) :
    Stable (schmidt k p ℓ) := by
  intro m hm f hf i
  rw [schmidt_eq_disk hp he hk hm] at hf
  rw [schmidt_eq_disk hp he hk hm.le]
  exact disk_stable (by omega) m hm f hf i

theorem transfer (hp : 2 ≤ p) (he : Even p) (hk : shellSize p ℓ ≤ k)
    (hm : n+2 ≤ ℓ) (ht : threshold p (n+2) ≤ ℓ)
    {f : P (n+1)} (hs : Statistics p f) (hg : IsHomogeneous f (target p (n+2)))
    (hc : ∀ d, firstCoeff d f ∈ U n p) (hout : f ∉ U (n+1) p) :
    window ℓ f ∉ schmidt k p ℓ (n+2) ∧
      ∀ i, cut i (window ℓ f) ∈ schmidt k p ℓ (n+1) := by
  have hw : target p (n+2)+1 ≤ ℓ + base p (n+1) := by
    unfold threshold at ht
    rw [Nat.succ_sub_one] at ht
    omega
  rw [schmidt_eq_disk hp he hk hm,schmidt_eq_disk hp he hk (show n+1 ≤ ℓ by omega)]
  constructor
  · exact fun h => hout ((window_mem_iff (by omega) he hs hg hc hw).mp h)
  · intro i
    rw [cut_window]
    exact ⟨_,hc i.val,rfl⟩

theorem order_bound (hp : 2 ≤ p) (he : Even p) (hk : shellSize p ℓ ≤ k)
    (hm : n+2 ≤ ℓ) (ht : threshold p (n+2) ≤ ℓ)
    {c : Fin ℓ → ℂ} (hn : ∀ i, c i ≠ 0)
    {H : Interaction ℓ} (h : H.Selects b (scaled c (schmidt k p ℓ)))
    {f : P (n+1)} (hs : Statistics p f) (hg : IsHomogeneous f (target p (n+2)))
    (hc : ∀ d, firstCoeff d f ∈ U n p) (hout : f ∉ U (n+1) p) :
    n+2 ≤ b := by
  obtain ⟨h₁,h₂⟩ := transfer hp he hk hm ht hs hg hc hout
  exact scaled_body hn (schmidt_stable hp he hk) h hm (window_skew (by omega) he hs) h₂ h₁

end FQHEResearch.OrbitalWindow
