import FQHEResearch.JainA05RankStabilityInitial
import FQHEResearch.JainA05RankStabilityExternalWord
import FQHEResearch.JainA05RankStabilityInternalWord

/-! Paper I, §11. Match the exterior block of an actual cleared
term to the enlarged Laurent matrix on all exterior coordinates. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA02RelativeIdeal

variable {n c p q r L : ℕ}

def enlarged (e : Layout (2*n) (r+1) (q+1)) (c : ℕ) (S : BlockRows (2*n) (r+1)) :
    BlockRows (2*(n+c)) (q+1) :=
  ⟨S.valᶜ.map (embed n c),by
    rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, S.property]
    have := layout_size e
    omega⟩

theorem enlarged_order (e : Layout (2*n) (r+1) (q+1)) (c : ℕ)
    (S : BlockRows (2*n) (r+1)) :
    embed n c ∘ outside e S = inside (enlarged e c S) :=
  Finset.orderEmbOfFin_unique _ (fun i => Finset.mem_map_of_mem _ (outside_mem e S i))
    ((embed_lt n c).comp (outside e S).strictMono)

theorem external_match (e : Layout (2*n) (r+1) (q+1)) (p : ℕ) (hn : 2 ≤ n)
    (hc : c = p*(r+1)+L) (u : List ℕ+) (hu : degreeWord u < L)
    (S : BlockRows (2*n) (r+1)) :
    detOn (adjusted L (degreeWord u) ∘ base n p ∘ outside e S) (outWord q (r+1) p u) =
      ∑ T, word (laurentDown n c p) u T (S.valᶜ.map (embed n c)) •
        wedgeDet (clearedPair p q L) ((chargedVandermonde : P q)^p) T := by
  have hs : Safe (degreeWord u) (enlarged e c S).val := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    rw [embed_weight]
    omega
  have he := projectOut_word p L u (enlarged e c S) hs
  have hq := layout_size e
  rw [projectOut,wedgeDet_apply,lowered_zero p L hn (by omega : q+1+(r+1) = 2*n) hc] at he
  rw [outWord,mul_assoc,detOn_W]
  have hR : shift (p*(r+1)) ∘ adjusted L (degreeWord u) ∘ base n p ∘ outside e S =
      lowered n c p L (degreeWord u) ∘ inside (enlarged e c S) := by
    rw [← enlarged_order]
    funext i
    exact initial_lowered p _ hu hc _
  rw [hR]
  exact he

end FQHEResearch.JainA05RankStability.Exterior
