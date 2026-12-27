import FQHEResearch.JainA08GraphRootFix

/-! After straightening the slot permutation, the two extra vertices
must each be a leaf of their own star. -/

namespace FQHEResearch.JainA08Graph

variable {r : ℕ} {σ π : Equiv.Perm (Vertex 1 r)}

theorem undo_paired (hp : Paired π) (hs : IsMove σ) : Paired (π.trans σ.symm) := by
  intro s
  have H := hs.edges (σ.symm (π (coreA s))) (σ.symm (π (coreB s)))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,edge,edge,(hp s).1,(hp s).2] at H
  simp only [Equiv.trans_apply]
  omega

private theorem not_anchor (hp : Paired σ) (hs : ∀ v, slot (σ v) = slot v)
    (s : Slot 1 r) (v : Vertex 1 r) (ha : v ≠ coreA s) (hb : v ≠ coreB s) :
    σ v ≠ anchor s := by
  have he := (zero_edge (σ.injective.ne (show coreA s ≠ coreB s by simp [coreA,coreB]))
    (hp s).1 (hp s).2).2
  rw [hs] at he
  rcases he with e | e
  · rw [show anchor s = _ from e]
    exact σ.injective.ne ha
  · rw [show anchor s = _ from e]
    exact σ.injective.ne hb

theorem leaf_a (hp : Paired σ) (hs : ∀ v, slot (σ v) = slot v) :
    ∃ a : Bool, σ (extraA 0) = if a then coreA (small 0) else extraA 0 := by
  have he : slot (σ (extraA 0)) = small 0 := hs _
  have hn : σ (extraA 0) ≠ coreB (small 0) :=
    not_anchor hp hs (small 0) _ (by simp [extraA,coreA]) (by simp [extraA,coreB])
  rcases hv : σ (extraA 0) with (s|i) | (s|i)
  · rw [hv] at he; exact ⟨true,congrArg coreA he⟩
  · rw [Subsingleton.elim i 0]; exact ⟨false,rfl⟩
  · rw [hv] at he; exact False.elim (hn (hv.trans (congrArg coreB he)))
  · rw [hv] at he; simp [slot,left,right,small,big] at he

theorem leaf_b (hp : Paired σ) (hs : ∀ v, slot (σ v) = slot v) :
    ∃ b : Bool, σ (extraB 0) = if b then coreB big else extraB 0 := by
  have he : slot (σ (extraB 0)) = big := hs _
  have hn : σ (extraB 0) ≠ coreA big :=
    not_anchor hp hs big _ (by simp [extraB,coreA]) (by simp [extraB,coreB])
  rcases hv : σ (extraB 0) with (s|i) | (s|i)
  · rw [hv] at he; exact False.elim (hn (hv.trans (congrArg coreA he)))
  · rw [hv] at he; simp [slot,left,right,small,big] at he
  · rw [hv] at he; exact ⟨true,congrArg coreB he⟩
  · rw [Subsingleton.elim i 0]; exact ⟨false,rfl⟩

theorem leaves_of_paired (hp : Paired σ) (hs : ∀ v, slot (σ v) = slot v) :
    ∃ a b w, (flips w).trans (leaves r a b) = σ := by
  obtain ⟨a,ha⟩ := leaf_a hp hs
  obtain ⟨b,hb⟩ := leaf_b hp hs
  let φ := leaves r a b
  have hm (v : Vertex 1 r) : slot ((σ.trans φ.symm) v) = slot v := by
    rw [← leaves_slot a b]
    change slot (φ (φ.symm (σ v))) = _
    rw [Equiv.apply_symm_apply,hs]
  have hA (i : Fin 1) : (σ.trans φ.symm) (extraA i) = extraA i := by
    unfold φ
    rw [Subsingleton.elim i 0,Equiv.trans_apply,Equiv.symm_apply_eq,ha,leaves_extraA]
  have hB (i : Fin 1) : (σ.trans φ.symm) (extraB i) = extraB i := by
    unfold φ
    rw [Subsingleton.elim i 0,Equiv.trans_apply,Equiv.symm_apply_eq,hb,leaves_extraB]
  obtain ⟨w,hw⟩ := flips_of_fixed hm hA hB
  exact ⟨a,b,w,restore_perm hw⟩

end FQHEResearch.JainA08Graph
