import FQHEResearch.ChargedC01Nodes

/-! The triangular argument only needs a bounded number of poles.
The smaller truncation is also used in the two-hole proof. -/

namespace FQHEResearch.ChargedC01
open JainA05LocalRows JainA02RelativeIdeal JainA02FluxBasis
noncomputable section

variable {S : Finset ℂ} {q m a p : ℕ}

abbrev Label (S : Finset ℂ) (q m a : ℕ) :=
  Σ r : Fin (a+1), Poles S r.val × Wedge (m-r.val) (q+1-r.val)

def layout (ha : a ≤ q+1) (r : Fin (a+1)) : Frame q r.val (q+1-r.val) :=
  Fintype.equivOfCardEq (by simp; omega)

def recordAt (ha : a ≤ q+1) (p m : ℕ) (i : Label S q m a) :=
  measured p S (nodes i.2.1) (layout ha i.1) (ordinaryRows (p*q+i.1.val) i.2.2)

def Short (S : Finset ℂ) (p m a : ℕ) (f : P q) : Prop :=
  ∃ (r : ℕ) (t : Args r) (v : Marks q r) (d : Fin (q+1) → Row),
    r ≤ a ∧ Function.Injective t ∧ (∀ i, t i ∈ S) ∧ Distinct v ∧
    (∀ i, v i = none → d i ∈ chargedOriginalRowSpace (m-r) ((p*q+r:ℕ):ℂ)) ∧
    Extracts (jet r) (state p S t v d) (denom q S * f)

theorem records (hp : 1 ≤ p) (hm : m+S.card+4 ≤ q+1)
    (ha : a ≤ q+1) (hb : a ≤ m) (hs : 0 ∉ S) (i : Label S q m a) :
    ∃ f : P q, (f ∈ (U q p ⊓ FluxSpace q (p*q+m) : Submodule ℂ (P q)) ∧ Short S p m a f) ∧
      ∀ l, reader hp hm l f = recordAt ha p m i l := by
  let Y := ordinaryRows (p*q+i.1.val) i.2.2
  let e := layout ha i.1
  obtain ⟨f,hf,he,hl⟩ := realize_full hp hm (by omega : i.1.val ≤ m) hs (nodes i.2.1) e Y
    (fun _ => basisRow_mem _ _ _)
  refine ⟨f,⟨hf,i.1.val,nodes i.2.1,marks e,dataRows e Y,by omega,nodes_inj _,nodes_in _,
    marks_distinct _,?_,he⟩,hl⟩
  intro j
  simp only [marks,dataRows,Function.comp_apply]
  cases e j with
  | inl k => simp
  | inr k => exact fun _ => basisRow_mem _ _ _

theorem triangular (hp : 1 ≤ p) (hm : m+S.card+4 ≤ q+1) (ha : a ≤ q+1)
    (i : Label S q m a) :
    ∃ l, recordAt ha p m i l ≠ 0 ∧
      ∀ j : Label S q m a, j.1.val ≤ i.1.val → j ≠ i → recordAt ha p m j l = 0 := by
  classical
  obtain ⟨r,T,A⟩ := i
  have hd : 1 ≤ p*q := Nat.mul_pos hp (by omega)
  obtain ⟨l,hl⟩ := read_same p T (layout ha r) (D:=p*q+r.val) (by omega) A
  refine ⟨columns (layout ha r) (nodes T) l,?_,?_⟩
  · change measured _ _ _ _ _ _ ≠ _
    rw [hl A,if_pos rfl,mul_one]
    exact normalization_ne _ _ (nodes_inj T)
  rintro ⟨r',T',A'⟩ (hr : r'.val ≤ r.val) hne
  by_cases hsub : T.val ⊆ T'.val
  · have hcard := Finset.card_le_card hsub
    have ht := (Finset.mem_powersetCard.mp T.prop).2
    have ht' := (Finset.mem_powersetCard.mp T'.prop).2
    have er : r' = r := Fin.ext (by omega)
    subst r'
    have et : T' = T := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    subst T'
    have hA : A' ≠ A := by intro he; subst A'; exact hne rfl
    exact (hl A').trans (by rw [if_neg hA,mul_zero])
  · exact away p T T' _ _ _ _ hsub

theorem independent_of_triangular {I V : Type} [Fintype I]
    [AddCommGroup V] [Module ℂ V] (rank : I → ℕ) (v : I → V)
    (h : ∀ i, ∃ l : V →ₗ[ℂ] ℂ, l (v i) ≠ 0 ∧
      ∀ j, rank j ≤ rank i → j ≠ i → l (v j) = 0) : LinearIndependent ℂ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let A := Finset.univ.filter fun j => c j ≠ 0
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image A rank ⟨i,Finset.mem_filter.mpr ⟨by simp,hi⟩⟩
  obtain ⟨l,hl,hrest⟩ := h k
  have he := congrArg l hc
  rw [map_sum,Finset.sum_eq_single k,map_smul,smul_eq_mul,map_zero] at he
  · exact mul_ne_zero (Finset.mem_filter.mp hk).2 hl he
  · intro j hj hne
    by_cases hcj : c j = 0
    · simp [hcj]
    rw [map_smul,hrest j (hmax j (Finset.mem_filter.mpr ⟨hj,hcj⟩)) hne,smul_zero]
  · simp

end
end FQHEResearch.ChargedC01
