import FQHEResearch.ChargedC02Extras
import FQHEResearch.ChargedC01Short

/-! Adjoin the extra point to the triangular family of (B.44).
Keep the witnesses for the extracted rows as well as their measurements. -/

namespace FQHEResearch.ChargedC02
open ChargedC01 JainA02RelativeIdeal JainA05LocalRows JainA02FluxBasis Exciton

variable {p a k q : ℕ} {T : Finset ℂ}

theorem marked_records (hp : 1 ≤ p) (hm : k+T.card+4 ≤ q+1)
    (ha : a ≤ q+1) (hb : a ≤ k) (hs : 0 ∉ T) (i : ChargedC01.Label T q k a) :
    ∃ f : capped p k q, f.val ∈ poleFamily p k q T ∧
      ∀ l, reader hp hm l f.val = recordAt ha p k i l := by
  obtain ⟨f,⟨hf,r,t,m,d,hr,ht,hT,hm',hd,he⟩,hl⟩ := records hp hm ha hb hs i
  exact ⟨⟨f,hf⟩,⟨r,t,m,d,le_trans hr hb,ht,hT,hm',hd,he⟩,hl⟩

theorem joined (hp : 1 ≤ p) (hc : T.card+2 = k) (ht : 0 ∉ T) :
    ∃ v : (ChargedC01.Label T (width k+1) k 2 ⊕ T) → capped p k (width k+1),
      LinearIndependent ℂ v := by
  have hm : k + T.card + 4 ≤ width k+1+1 := by rw [width_eq]; omega
  have ha : 2 ≤ width k+1+1 := by omega
  choose u hu hr using marked_records hp hm ha (by omega : 2 ≤ k) ht
  obtain ⟨D,v,hv,hw,ho⟩ := extras hp hc ht
  let W := capped p k (width k+1)
  let rank : (ChargedC01.Label T (width k+1) k 2 ⊕ T) → ℕ :=
    Sum.elim (fun i => i.1.val) (fun _ => 3)
  refine ⟨Sum.elim u v,independent_of_triangular rank _ ?_⟩
  rintro (i|i)
  · obtain ⟨l,hl,hd⟩ := triangular hp hm ha i
    refine ⟨(reader hp hm l).comp W.subtype,?_,?_⟩
    · exact ne_of_eq_of_ne (hr i l) hl
    rintro (j|j) hji hne
    · exact (hr j l).trans (hd j hji (fun e => hne (congrArg Sum.inl e)))
    · change 3 ≤ i.1.val at hji
      omega
  · refine ⟨(D i).comp W.subtype,hv i,?_⟩
    rintro (j|j) _ hne
    · exact ho i _ (hu j)
    · exact hw j i (fun e => hne (congrArg Sum.inr e.symm))

end FQHEResearch.ChargedC02
