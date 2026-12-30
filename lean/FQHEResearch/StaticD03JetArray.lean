import FQHEResearch.StaticD03Parity

/-! A coefficient representation of the planar contact outputs.
A mixed bar pair has separate symmetric (bar-center) and antisymmetric
(relative-bar) amplitudes. The double-bar relative term is redundant
for detecting the kernel and is fixed by the double-bar center term. -/

namespace FQHEResearch.StaticD03.Plane
open MvPolynomial
noncomputable section

abbrev Jets (n l : ℕ) := {q : Fin n × Fin n // q.1 ≠ q.2} →
  Pattern n → Bool → Fin (l+1) → P n

def channels {n : ℕ} (l : ℕ) (F : Wave (n+1)) : Jets (n+1) l :=
  fun q s bar k =>
  let i := q.val.1
  let j := q.val.2
  let f := F s
  let g := F (s ∘ Equiv.swap i j)
  if s i = s j then (displace i j f).coeff k.val
  else if bar then
    if k.val < l then (displace i j (f - g)).coeff k.val else 0
  else (displace i j (f + g)).coeff k.val

theorem channels_zero_iff {n l : ℕ} {F : Wave (n+1)} :
    channels l F = 0 ↔ Zero l F := by
  constructor
  · intro h i j hij s
    let q : {q : Fin (n+1) × Fin (n+1) // q.1 ≠ q.2} := ⟨(i,j),hij⟩
    have he (b : Bool) (k : Fin (l+1)) : channels l F q s b k = 0 := by rw [h]; rfl
    split_ifs with hs
    · exact fun k hk => by simpa [channels, q, hs] using he false ⟨k,hk⟩
    · constructor
      · exact fun k hk => by simpa [channels, q, hs] using he false ⟨k,hk⟩
      · intro k hk
        simpa [channels, q, hs, hk] using he true ⟨k,by omega⟩
  · intro h
    funext q s b k
    obtain ⟨⟨i,j⟩,hne⟩ := q
    have hz := h i j hne s
    simp only [channels, Pi.zero_apply]
    split_ifs at hz ⊢
    all_goals first | exact hz k.val k.isLt | exact hz.1 k.val k.isLt |
      exact hz.2 k.val (by assumption) | rfl

end
end FQHEResearch.StaticD03.Plane