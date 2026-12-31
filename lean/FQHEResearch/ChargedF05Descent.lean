import FQHEResearch.ChargedF05Layers

/-! W.8. The induction starts at the vacuum sector, hence includes
a possible scalar. Only exactness at the final sector is needed. -/

namespace FQHEResearch.OrbitalWindow

variable {ℓ m a b : ℕ} {S : Sectors ℓ}

/-- Downward closure under each individual orbital annihilation. -/
def Stable (S : Sectors ℓ) : Prop :=
  ∀ m < ℓ, ∀ f ∈ S (m+1), ∀ i, cut i f ∈ S m

namespace Interaction

variable {H : Interaction ℓ}

theorem isolate (h : m ≤ b) {f : State ℓ m} (hz : H.act b m f = 0)
    (hl : ∀ a < m, H.layer a m f = 0) : H.layer m m f = 0 := by
  rwa [act_eq _ h,Finset.sum_eq_zero (fun a ha => hl a (Finset.mem_range.mp ha)),
    zero_add] at hz

/-- Signed cancellations across different body orders disappear on a
downward closed family if one common operator annihilates all sectors. -/
theorem no_cancellation (hs : Stable S)
    (hz : ∀ n ≤ ℓ, ∀ g ∈ S n, Skew _ g → H.act b n g = 0)
    (hm : m ≤ ℓ) {f : State ℓ m} (hf : f ∈ S m) (hf' : Skew _ f)
    (a : ℕ) (ha : a ≤ b) : H.layer a m f = 0 := by
  induction m generalizing a with
  | zero =>
    cases a with
    | zero => exact isolate ha (hz _ hm _ hf hf') (by intro j hj; omega)
    | succ a => exact H.layer_high (by omega) f
  | succ m ih =>
    have hl (j : ℕ) (hj : j < m+1) (hb : j ≤ b) : H.layer j (m+1) f = 0 :=
      H.layer_zero (by omega) hf' fun i =>
        ih (by omega) (hs _ hm f hf i) (hf'.cut_mem i) j hb
    rcases lt_trichotomy a (m+1) with h | rfl | h
    · exact hl a h ha
    · exact isolate ha (hz _ hm _ hf hf') (fun j hj => hl j hj (by omega))
    · exact H.layer_high h f

theorem deletion (hs : Stable S) (h : H.Selects b S) (hm : m < ℓ) (hb : b ≤ m)
    {f : State ℓ (m+1)} (hf : Skew _ f) (hd : ∀ i, cut i f ∈ S m) :
    f ∈ S (m+1) := by
  apply (h _ hm f hf).mp
  rw [act,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  have hab := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  refine H.layer_zero (hab.trans hb) hf fun i => ?_
  exact no_cancellation hs (fun n hn g hg hg' => (h n hn g hg').mpr hg)
    hm.le (hd i) (hf.cut_mem i) a hab

theorem body_lower_bound (hs : Stable S) (h : H.Selects b S) (hm : m < ℓ)
    {f : State ℓ (m+1)} (hf : Skew _ f) (hd : ∀ i, cut i f ∈ S m) (hout : f ∉ S (m+1)) :
    m+1 ≤ b := by
  by_contra! hb
  exact hout (deletion hs h hm (by omega) hf hd)

end Interaction

end FQHEResearch.OrbitalWindow
