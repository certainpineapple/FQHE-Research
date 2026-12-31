import FQHEResearch.PairedH03Kernel

/-! Directed omission expansion of the ordinary branch. A blue row
omits one outgoing factor. Opposite omissions are prohibited, so that
every surviving pair has one label of each color. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

def admissible (D U : Finset I) (p : I → I) : Prop :=
  (∀ i ∈ D, p i ∈ U ∧ p i ≠ i ∧ p (p i) ≠ i) ∧ ∀ i ∉ D, p i = i

def arrows (D U : Finset I) : Finset (I → I) := by
  classical
  exact univ.filter (admissible D U)

@[simp] theorem arrows_iff : p ∈ arrows D U ↔ admissible D U p := by
  classical
  simp [arrows]

def cut (D : Finset I) (p : I → I) (i : I) := if i ∈ D then p i else i

def join (D : Finset I) (p q : I → I) (i : I) := if i ∈ D then p i else q i

omit [Fintype I] in
theorem cut_mem (h : admissible B U p) (hd : D ⊆ B) (hs : ∀ i ∈ D, p i ∈ S) :
    admissible D S (cut D p) := by
  refine ⟨fun i hi => ?_,fun i hi => by simp [cut,hi]⟩
  obtain ⟨_,hn,h2⟩ := h.1 i (hd hi)
  simp only [cut,if_pos hi]
  exact ⟨hs i hi,hn,by split <;> assumption⟩

omit [Fintype I] in
theorem join_mem (h : admissible D S p) (g : admissible E U q)
    (hs : S ⊆ U) (hd : Disjoint S E) (he : D ⊆ S) :
    admissible (D ∪ E) U (join D p q) := by
  have hn (i) (hi : i ∈ E) : i ∉ S := fun h => disjoint_left.mp hd h hi
  constructor
  · intro i hi
    rcases mem_union.mp hi with hD|hE
    · obtain ⟨hp,hp',hp''⟩ := h.1 i hD
      simp only [join,if_pos hD]
      refine ⟨hs hp,hp',?_⟩
      split
      · exact hp''
      rw [g.2 _ (disjoint_left.mp hd hp)]
      exact hp'
    have hiD : i ∉ D := fun h => hn _ hE (he h)
    obtain ⟨hq,hq',hq''⟩ := g.1 i hE
    simp only [join,if_neg hiD]
    refine ⟨hq,hq',?_⟩
    split
    · rename_i h'
      intro hx
      exact hn _ hE (hx ▸ (h.1 _ h').1)
    exact hq''
  · intro i hi
    simp only [mem_union,not_or] at hi
    simp [join,hi.1,g.2 _ hi.2]

def closed (D E S U : Finset I) :=
  (arrows (D ∪ E) U).filter (fun p => ∀ i ∈ D, p i ∈ S)

theorem sum_closed (hs : S ⊆ U) (hd : Disjoint S E) (he : D ⊆ S) (F : (I → I) → R) :
    (∑ p ∈ closed D E S U, F p) =
      ∑ p ∈ arrows D S, ∑ q ∈ arrows E U, F (join D p q) := by
  rw [← sum_product']
  apply sum_bij' (fun p _ => (cut D p,cut E p)) (fun v _ => join D v.1 v.2)
  · intro p hp
    obtain ⟨ha,hc⟩ := mem_filter.mp hp
    rw [arrows_iff] at ha
    exact mem_product.mpr ⟨arrows_iff.mpr (cut_mem ha subset_union_left hc),
      arrows_iff.mpr (cut_mem ha subset_union_right (fun i hi => (ha.1 _ (mem_union_right _ hi)).1))⟩
  · rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    rw [arrows_iff] at hp hq
    exact mem_filter.mpr ⟨arrows_iff.mpr (join_mem hp hq hs hd he),fun i hi => by
      simp only [join,if_pos hi]; exact (hp.1 i hi).1⟩
  · intro p hp
    have h := arrows_iff.mp (mem_filter.mp hp).1
    funext i
    simp only [cut,join]
    split_ifs <;> first | rfl | exact (h.2 i (by simp_all)).symm
  · rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    rw [arrows_iff] at hp hq
    apply Prod.ext <;> funext i
    · by_cases hi : i ∈ D
      · simp [cut,join,hi]
      simp only [cut,if_neg hi]; exact (hp.2 i hi).symm
    by_cases hi : i ∈ E
    · simp [cut,join,hi,show i ∉ D from fun h => disjoint_left.mp hd (he h) hi]
    simp only [cut,if_neg hi]; exact (hq.2 i hi).symm
  · intro p hp
    have h := arrows_iff.mp (mem_filter.mp hp).1
    congr 1
    funext i
    simp only [cut,join]
    split_ifs <;> first | rfl | exact h.2 i (by simp_all)

end FQHEResearch.PairedH03.Graph
