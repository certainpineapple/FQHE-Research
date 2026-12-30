import FQHEResearch.ChargedC01Read
import FQHEResearch.ChargedF03Rows

/-! Label the poles and the ordinary wedge independently. -/

namespace FQHEResearch.ChargedC01
open ManyHoles JainA05LocalRows JainA02RelativeIdeal
noncomputable section

variable {S : Finset ℂ} {r b m q p : ℕ}

abbrev Poles (S : Finset ℂ) (r : ℕ) := {T // T ∈ S.powersetCard r}

def enumeration (T : Poles S r) : Fin r ≃ ↥T.val :=
  Fintype.equivOfCardEq (by
    simpa using (Finset.mem_powersetCard.mp T.prop).2.symm)

def nodes (T : Poles S r) : Args r := fun i => (enumeration T i).val

theorem nodes_inj (T : Poles S r) : Function.Injective (nodes T) :=
  Subtype.val_injective.comp (enumeration T).injective

theorem nodes_mem (T : Poles S r) (i : Fin r) : nodes T i ∈ T.val :=
  (enumeration T i).prop

theorem nodes_in (T : Poles S r) (i : Fin r) : nodes T i ∈ S :=
  (Finset.mem_powersetCard.mp T.prop).1 (nodes_mem T i)

theorem nodes_surj (T : Poles S r) {z : ℂ} (hz : z ∈ T.val) : ∃ i, nodes T i = z :=
  ⟨(enumeration T).symm ⟨z,hz⟩,congrArg Subtype.val ((enumeration T).apply_symm_apply ⟨z,hz⟩)⟩

theorem away {r' b' : ℕ} (p : ℕ) (T : Poles S r) (T' : Poles S r')
    (e : Frame q r b) (e' : Frame q r' b') (Y : Fin b' → Row) (l : Read b)
    (h : ¬ T.val ⊆ T'.val) :
    measured p S (nodes T') e' Y (columns e (nodes T) l) = 0 := by
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp h
  obtain ⟨i,rfl⟩ := nodes_surj T hz
  apply read_missing _ _ _ _ _ (nodes_in T i)
    (fun j he => hz' (he.symm ▸ nodes_mem T' j)) (e.symm (.inl i))
  simp [columns]

abbrev Wedge (m b : ℕ) := chargedWedgeIndex (m+2) b

def ordinaryRows (D : ℕ) (A : Wedge m b) : Fin b → Row :=
  basisRow D m ∘ chargedWedgeTuple A

theorem read_same (p : ℕ) (T : Poles S r) (e : Frame q r b)
    {D : ℕ} (hD : 1 ≤ D) (A : Wedge m b) :
    ∃ l : Read b, ∀ B : Wedge m b,
      measured p S (nodes T) e (ordinaryRows D B) (columns e (nodes T) l) =
        normalization p S (nodes T) * (if B = A then 1 else 0) := by
  classical
  obtain ⟨L,hL⟩ := recover hD p m S (nodes T)
  refine ⟨L ∘ chargedWedgeTuple A,fun B => ?_⟩
  rw [read_matching p (nodes_inj T) (nodes_in T)]
  congr 1
  simp only [lowerBlock,ordinaryRows,Function.comp_apply,hL]
  exact chargedWedgeBasisTensor_eval B A

theorem enough_poles (s : ℕ) : ∃ S : Finset ℂ, S.card = s ∧ 0 ∉ S := by
  let f : ℕ → ℂ := fun i => (i+1 : ℕ)
  have hi : Function.Injective f := by
    intro a b he
    exact Nat.succ.inj (Nat.cast_injective (R:=ℂ) he)
  refine ⟨(Finset.range s).image f,by rw [Finset.card_image_of_injective _ hi,Finset.card_range],?_⟩
  intro h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
  exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)) he

end
end FQHEResearch.ChargedC01
