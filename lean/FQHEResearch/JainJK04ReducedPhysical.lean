import FQHEResearch.JainJK04Reduced
import FQHEResearch.JainJK04ReducedPairPhysical
import FQHEResearch.JainJK04ReducedColumnPhysical
import FQHEResearch.JainJK04ReducedSixPhysical

namespace FQHEResearch.JainJK04ReducedRank
open JainA06 JainJK04Reduced JainJK02NormalizedMultiplet

/-- Abstract finite-vector dispatch; the concrete nested Hilbert
space types never enter the Fin case calculation. -/
private theorem fin4_pred {X : Type*} (P : X→Prop) (a b c d : X)
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (i : Fin 4) :
    P (![a,b,c,d] i) := by
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem reducedAt_physical {p : ℕ} (hp : 1≤p) (M : ℕ) (t : ℂ) (i : Index p) :
    Physical p (reducedAt hp M t i).dir := by
  let P : Term M→Prop := fun x=>Physical p x.dir
  change P (reducedAt hp M t i)
  rcases i with i|i
  · exact pair_physical M p i
  · change P (![⟨2,singleColumn M hp (by decide) (by decide)⟩,
        ⟨3,singleColumn M hp (by decide) (by decide)⟩,
        ⟨4,singleColumn M hp (by decide) (by decide)⟩,
        ⟨5,directionAt p M t⟩] i)
    apply fin4_pred
    · exact column_physical (k:=2) hp M (by decide) (by decide)
    · exact column_physical (k:=3) hp M (by decide) (by decide)
    · exact column_physical (k:=4) hp M (by decide) (by decide)
    · exact direction_physical p M t

end FQHEResearch.JainJK04ReducedRank
