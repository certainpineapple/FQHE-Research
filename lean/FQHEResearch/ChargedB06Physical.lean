import FQHEResearch.ChargedB06Testing
import FQHEResearch.ChargedB06Slice
import FQHEResearch.ChargedB06Local
import FQHEResearch.ChargedB06Residual
import FQHEResearch.ChargedB03Kernel
import FQHEResearch.JainA09Multiplets

/-! On a highest-weight state of the two small shells, all original
six-particle projectors vanish exactly when the residual passes B.20. -/

namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert
open JainA02PhysicalRelative JainA02FluxOperators JainA02GlobalRaise
open JainA01OriginalHamiltonian JainA01LocalRieszDirection JainA01SpectatorLadders
open JainA01DirectionalQ JainA01EllBinding JainA08Occupation

variable {n f D r M : ℕ} {v : P (n+5)}

theorem Leading.all_Q (hv : Leading f D v)
    (w : FluxSpace (n+5) M) (he : w.val = dress (n+5) (r+1) v) :
    (∀ S, QAt (r+1) S (physicalEquiv _ _ w) = 0) ↔
    ∀ t, ellLocal (r+1) M (spectatorExtractH (splitSix n) t (physicalEquiv _ _ w)) = 0 := by
  have hr : raiseFlux Finset.univ w = 0 := by
    apply Subtype.ext
    change globalRaise w.val = 0
    rw [he,dress_raising,hv.raising,map_zero]
  have hs : Statistics (r+1) w.val := by rw [he]; exact hv.statistics _
  have bind (S : Finset (Fin (n+6))) (hS : S.card = 6) :
      QAt (r+1) S (physicalEquiv _ _ w) = 0 ↔
      ∀ t, ellLocal (r+1) M (spectatorExtractH (frameFor S hS) t (physicalEquiv _ _ w)) = 0 := by
    obtain ⟨o,ho⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    rw [QAt,dif_pos hS]
    apply directionalQ_ell_iff _ _ _ (by omega) _ hr hs
    rw [frame_clusterSet,← relative_equals_highest_sectors S o ho,relativeH_mem,he]
    have h := hv.dressed_order (r+1) S o ho
    rw [hS] at h
    convert h using 2
    norm_num [lower,sixCut,Nat.choose]
    omega
  constructor
  · intro h
    have hc := clusterSet_card (splitSix n)
    exact all_ell_frames _ (splitSix n) w hs ((bind _ hc).mp (h _))
  · intro h S
    by_cases hS : S.card = 6
    · exact (bind S hS).mpr (all_ell_frames (splitSix n) _ w hs h)
    · simp [QAt,hS]

theorem Leading.physical_test (hv : Leading f D v) (hn : n = 1 ∨ n = 2)
    (w : FluxSpace (n+5) M) (he : w.val = dress (n+5) (r+1) v) (hm : 5*r+7 ≤ M) :
    (∀ S, QAt (r+1) S (physicalEquiv _ _ w) = 0) ↔ TestAll (r+1) f D v := by
  rw [hv.all_Q w he, ← observe_all w hm,he,hv.test_iff hn]

end FQHEResearch.ChargedB06
