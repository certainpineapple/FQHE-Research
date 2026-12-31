import FQHEResearch.PairedH03PairTest
import FQHEResearch.PairedH03Experiment
import FQHEResearch.PairedH03PairedLower
import FQHEResearch.PairedH03Top

/-! Separation of the paired span from every ordinary test. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}

variable {d : ℤ}

theorem Experiment.small (E : Experiment N R d)
    (hm : Large (N+1) R) (h : Population (N+1) R j d)
    {c n : ℕ} (hs : a+c = N+1)
    (he : 6*a.choose 2 + 2*c.choose 2 + n = blockDegree (N+1) j) : a < E.K.card := by
  have ha : 4*(a:ℤ) - (N+1:ℕ) ∈ charges true (N+1) j := by
    rw [mem_charges]
    constructor
    · change (4*(a:ℤ) - (N+1:ℕ) + (N+1:ℕ)) % 4 = 0
      omega
    have := paired_degree hs
    have := block_int hm j
    omega
  have hb := h.separation (allowed hm h.low ha) _ E.many
  unfold smallGroup at hb
  omega

theorem Experiment.paired (E : Experiment N R d)
    (hm : Large (N+1) R) (h : Population (N+1) R j d)
    {p : P N} (hp : p ∈ pairedSpace N j) : testEval E.z E.v p = 0 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a,c,n,hs,_,he,q,_,rfl⟩ := hp
    exact test_average E.scene (E.small hm h hs he) _ _
  | zero => exact map_zero _
  | add p q _ _ hp hq => rw [map_add,hp,hq,add_zero]
  | smul z p _ hp => rw [smul_eq_C_mul,map_mul,hp,mul_zero]

end FQHEResearch.PairedH03
