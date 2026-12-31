import FQHEResearch.JainJK02MarkedVandermonde

open scoped BigOperators
namespace FQHEResearch.JainJK02IncidenceField
open JainJK02MarkedVandermonde JainA02Eq14Factors

variable {N : ℕ}

def otherEndpoint (l : Fin (N+1)) (e : Edge N) : Fin (N+1) :=
  if e.val.1=l then e.val.2 else e.val.1

/-- Canonical incidence orientation contributes exactly
1/(z_l-z_j), independently of whether the neighbor precedes
or follows l. -/
theorem incidence_other (z : Fin (N+1)→ℂ) (l : Fin (N+1)) (e : Edge N)
    (h : e.val.1=l ∨ e.val.2=l) :
    incidence z e l=(z l-z (otherEndpoint l e))⁻¹ := by
  have hne : e.val.1≠e.val.2 := fun h=> (ne_of_lt e.prop) (congrArg Fin.val h)
  rcases h with h|h
  · unfold incidence otherEndpoint
    rw [h,if_pos rfl,if_pos rfl]
    rw [show z e.val.2-z l=-(z l-z e.val.2) by ring,inv_neg,neg_neg]
  · have h' : e.val.1≠l := fun h1=>hne (h1.trans h.symm)
    unfold incidence otherEndpoint
    rw [if_neg h'.symm,if_pos h.symm,if_neg h',h]

/-- Every physical other label occurs exactly once among the
edges incident on l. This converts the regrouped field into
the literal S_l in the manuscript. -/
theorem incidenceSum_eq (z : Fin (N+1)→ℂ) (l : Fin (N+1)) :
    incidenceSum z l=∑ j∈(Finset.univ : Finset (Fin (N+1))).erase l,(z l-z j)⁻¹ := by
  classical
  let I : Finset (Edge N) := Finset.univ.filter (fun e=>e.val.1=l ∨ e.val.2=l)
  have hI : (∑ e∈I,incidence z e l)=incidenceSum z l := by
    unfold incidenceSum
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e _ he
    have h : ¬(e.val.1=l ∨ e.val.2=l) := by simpa [I] using he
    have h1 : l ≠ e.val.1 := fun hh => h (Or.inl hh.symm)
    have h2 : l ≠ e.val.2 := fun hh => h (Or.inr hh.symm)
    simp only [incidence,if_neg h1,if_neg h2]
  rw [← hI]
  refine Finset.sum_bij (fun e _=>otherEndpoint l e) ?_ ?_ ?_ ?_
  · intro e he
    have hi : e.val.1=l ∨ e.val.2=l := (Finset.mem_filter.mp he).2
    have hne : e.val.1≠e.val.2 := fun h=> (ne_of_lt e.prop) (congrArg Fin.val h)
    rcases hi with h|h
    · simp [otherEndpoint,h,show e.val.2≠l from fun h2=>hne (h.trans h2.symm)]
    · have h' : e.val.1≠l := fun h1=>hne (h1.trans h.symm)
      simp [otherEndpoint,h']
  · intro e he f hf h
    have he' := (Finset.mem_filter.mp he).2
    have hf' := (Finset.mem_filter.mp hf).2
    have hneE : e.val.1≠e.val.2 := fun h=> (ne_of_lt e.prop) (congrArg Fin.val h)
    have hneF : f.val.1≠f.val.2 := fun h=> (ne_of_lt f.prop) (congrArg Fin.val h)
    rcases he' with he'|he' <;> rcases hf' with hf'|hf'
    · apply Subtype.ext
      simp [otherEndpoint,he',hf'] at h
      exact Prod.ext (he'.trans hf'.symm) h
    · have hn : f.val.1≠l := fun h1=>hneF (h1.trans hf'.symm)
      simp [otherEndpoint,he',hn] at h
      have hE := e.prop
      have hF := f.prop
      rw [he',h] at hE
      rw [hf'] at hF
      omega
    · have hn : e.val.1≠l := fun h1=>hneE (h1.trans he'.symm)
      simp [otherEndpoint,hf',hn] at h
      have hE := e.prop
      have hF := f.prop
      rw [he',h] at hE
      rw [hf'] at hF
      omega
    · have hnE : e.val.1≠l := fun h1=>hneE (h1.trans he'.symm)
      have hnF : f.val.1≠l := fun h1=>hneF (h1.trans hf'.symm)
      simp [otherEndpoint,hnE,hnF] at h
      exact Subtype.ext (Prod.ext h (he'.trans hf'.symm))
  · intro j hj
    have hne : j≠l := (Finset.mem_erase.mp hj).1
    by_cases h : l<j
    · let e : Edge N := ⟨(l,j),h⟩
      exact ⟨e,by simp [I,e],by simp [otherEndpoint,e]⟩
    · have hjl : j<l := lt_of_le_of_ne (le_of_not_gt h) hne
      let e : Edge N := ⟨(j,l),hjl⟩
      exact ⟨e,by simp [I,e],by simp [otherEndpoint,e,hne]⟩
  · intro e he
    exact incidence_other z l e (Finset.mem_filter.mp he).2

end FQHEResearch.JainJK02IncidenceField
