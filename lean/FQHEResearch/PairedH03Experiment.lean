import FQHEResearch.PairedH03Leading
import FQHEResearch.PairedH03Test
import FQHEResearch.PairedH03SumLead

/-! The leading term survives the full coloring sum. The same line
detects no smaller ordinary sector at that order. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}


variable {d d' : ℤ}

structure Experiment (N R : ℕ) (d : ℤ) where
  K : Finset (Fin (redSize (N+1) d))
  L : Finset (Fin (redSize (N+1) d))
  v : Fin (N+1) → Fin (redSize (N+1) d) × Bool
  z : Fin (redSize (N+1) d) → ℂ
  scene : Scene v K L
  many : min (blueSize (N+1) d) (redSize (N+1) d-R) ≤ K.card
  blue : K.card + L.card = blueSize (N+1) d

def Experiment.high (E : Experiment N R d) (P : P N) : Prop :=
  Polynomial.X^(2*E.L.card+1) ∣ testEval E.z E.v P

theorem Experiment.lower (E : Experiment N R d) (h : Population (N+1) R j d)
    (h' : Population (N+1) R j d') (hl : d' < d) (t : ℂ)
    (Q : Poly (PairVar (redSize (N+1) d') (blueSize (N+1) d'))) :
    E.high (ordinary N t Q) :=
  test_lower E.scene (by rw [E.blue]; exact h'.lt h hl) Q t E.z

theorem ordinary_detect (ht : t ≠ 0) (h : Population (N+1) R j d)
    {Q : Poly (PairVar (redSize (N+1) d) (blueSize (N+1) d))}
    (hQ : Q ∈ inputSpace (N+1) j d) (hn : Q ≠ 0) :
    ∃ E : Experiment N R d, ¬ E.high (ordinary N t Q) := by
  have hd (i) : degreeOf (.inr i) Q ≤ R :=
    (degreeOf_le_totalDegree _ _).trans (hQ.1.totalDegree_le.trans
      ((Nat.sub_le _ _).trans h.low))
  obtain ⟨K,L,v,z,H,hk,hb,hp⟩ := leading_exists ht h.enough hd hn
  let e : Coloring N (redSize (N+1) d) (blueSize (N+1) d) :=
    Fintype.equivOfCardEq (by simp [PairVar,h.sum])
  refine ⟨⟨K,L,v ∘ e,z,H.toScene.relabel e,hk,hb⟩,?_⟩
  change ¬ Polynomial.X^(2*L.card+1) ∣ testEval z (v ∘ e) (ordinary N t Q)
  rw [ordinary,map_sum]
  apply Starts.not_dvd
  apply sum_lead hp
  · refine ⟨e,?_⟩
    rw [test_term]
    have he : (v ∘ e) ∘ e.symm = v := by funext i; simp
    rw [he]
  intro g hg
  have hf := (test_fit (H.toScene.relabel e) hb.ge g Q hg).2
  rw [test_term,slots_eq hQ.2 hf H]

end FQHEResearch.PairedH03
