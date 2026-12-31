import FQHEResearch.JainJK02MatchingEdge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push

open scoped BigOperators
namespace FQHEResearch.JainJK02MatchingSets
attribute [local instance] Classical.propDecidable

variable {ι R : Type*} [CommRing R]

/-- Distinct edges may have no common endpoint. The edge set in
the physical application already has exactly one orientation i<j,
so its disjoint subsets enumerate ordinary unordered matchings. -/
def disjointEndpoints (s : Finset (ι×ι)) : Prop :=
  ∀ e∈s, ∀ f∈s, e≠f →
    e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2

noncomputable def edgeTerm (ε : ι→R) (b : ι×ι→R) (e : ι×ι) : R :=
  b e*ε e.1*ε e.2

theorem shared_endpoint_product_zero (ε : ι→R) (b : ι×ι→R)
    (hε : ∀ i,ε i*ε i=0) (e f : ι×ι)
    (h : e.1=f.1 ∨ e.1=f.2 ∨ e.2=f.1 ∨ e.2=f.2) :
    edgeTerm ε b e*edgeTerm ε b f=0 := by
  unfold edgeTerm
  rcases h with h|h|h|h
  · rw [← h]
    calc
      _=b e*b f*ε e.2*ε f.2*(ε e.1*ε e.1):=by ring
      _=0:=by rw [hε,mul_zero]
  · rw [← h]
    calc
      _=b e*b f*ε e.2*ε f.1*(ε e.1*ε e.1):=by ring
      _=0:=by rw [hε,mul_zero]
  · rw [← h]
    calc
      _=b e*b f*ε e.1*ε f.2*(ε e.2*ε e.2):=by ring
      _=0:=by rw [hε,mul_zero]
  · rw [← h]
    calc
      _=b e*b f*ε e.1*ε f.1*(ε e.2*ε e.2):=by ring
      _=0:=by rw [hε,mul_zero]

theorem nondisjoint_product_zero (ε : ι→R) (b : ι×ι→R)
    (hε : ∀ i,ε i*ε i=0) (s : Finset (ι×ι))
    (hs : ¬disjointEndpoints s) :
    (∏ e∈s,edgeTerm ε b e)=0 := by
  classical
  unfold disjointEndpoints at hs
  push_neg at hs
  obtain ⟨e,he,f,hf,hne,hshare⟩:=hs
  have hshare' : e.1=f.1 ∨ e.1=f.2 ∨ e.2=f.1 ∨ e.2=f.2 := by
    by_cases h1 : e.1=f.1
    · exact Or.inl h1
    · by_cases h2 : e.1=f.2
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : e.2=f.1
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (hshare h1 h2 h3)))
  have hfe : f∈s.erase e := Finset.mem_erase.mpr ⟨hne.symm,hf⟩
  rw [← Finset.mul_prod_erase s (edgeTerm ε b) he,
    ← Finset.mul_prod_erase (s.erase e) (edgeTerm ε b) hfe,← mul_assoc]
  rw [shared_endpoint_product_zero ε b hε e f hshare',zero_mul]

/-- The product over all edges expands over exactly disjoint
partial matchings; intersecting subsets vanish identically. -/
theorem matching_product (ε : ι→R) (b : ι×ι→R)
    (hε : ∀ i,ε i*ε i=0) (s : Finset (ι×ι)) :
    (∏ e∈s,(1+edgeTerm ε b e))=
      ∑ T∈s.powerset, if disjointEndpoints T then
        ∏ e∈T,edgeTerm ε b e else 0 := by
  classical
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : disjointEndpoints T
  · rw [if_pos h]
  · rw [if_neg h,nondisjoint_product_zero ε b hε T h]

end FQHEResearch.JainJK02MatchingSets
