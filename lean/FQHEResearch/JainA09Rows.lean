import FQHEResearch.JainA09RowCost

/-! Paper I, §26. The two four-body and two six-body determinants
in the order printed in the paper, plus the unique five-body row list. -/

namespace FQHEResearch.JainA09Rows
open FQHEResearch
open JainA05RankStability.Exterior JainA09MonomialRows JainA09RowCost
open JainA02RelativeIdeal

def rows4 (d : Bool) : Fin 4 → Label :=
  ![(true,0),(false,0),(true,1),(d,if d then 2 else 1)]

def rows5 : Fin 5 → Label := ![(true,0),(false,0),(true,1),(false,1),(true,2)]

def rows6 (d : Bool) : Fin 6 → Label :=
  ![(true,0),(false,0),(true,1),(false,1),(true,2),(d,if d then 3 else 2)]

noncomputable def L4 (p : ℕ) : Submodule ℂ (P 3) :=
  Submodule.span ℂ (Set.range fun d => det p (rows4 d))

noncomputable def L6 (p : ℕ) : Submodule ℂ (P 5) :=
  Submodule.span ℂ (Set.range fun d => det p (rows6 d))

def low2 : Finset Label := {(true,0),(false,0),(true,1)}

def low3 : Finset Label := {(true,0),(false,0),(true,1),(false,1),(true,2)}

theorem low2_mem (a : Label) : a ∈ low2 ↔ ordinaryWeight a < 2 := by
  obtain ⟨d,m⟩ := a
  cases d <;> simp [low2,ordinaryWeight] <;> omega

theorem low3_mem (a : Label) : a ∈ low3 ↔ ordinaryWeight a < 3 := by
  obtain ⟨d,m⟩ := a
  cases d <;> simp [low3,ordinaryWeight] <;> omega

theorem four_used (b : Fin 4 → Label) (hi : Function.Injective b)
    (hw : ∑ i, ordinaryWeight (b i) = 4) : ∃ d, used b = used (rows4 d) := by
  have hc := saturation b hi low2 low2_mem (by rw [hw]; decide)
  obtain ⟨⟨d,m⟩,h,he⟩ := last_row hi low2 low2_mem (by decide) hc
  refine ⟨d,he.trans ?_⟩
  cases d <;> simp [ordinaryWeight] at h <;> subst m <;> decide

theorem five_used (b : Fin 5 → Label) (hi : Function.Injective b)
    (hw : ∑ i, ordinaryWeight (b i) = 6) : used b = used rows5 := by
  have hc := saturation b hi low3 low3_mem (by rw [hw]; decide)
  have he : low3 = used b := Finset.eq_of_subset_of_card_le hc.1 (by rw [used_card hi]; decide)
  rw [← he]
  decide

theorem six_used (b : Fin 6 → Label) (hi : Function.Injective b)
    (hw : ∑ i, ordinaryWeight (b i) = 9) : ∃ d, used b = used (rows6 d) := by
  have hc := saturation b hi low3 low3_mem (by rw [hw]; decide)
  obtain ⟨⟨d,m⟩,h,he⟩ := last_row hi low3 low3_mem (by decide) hc
  refine ⟨d,he.trans ?_⟩
  cases d <;> simp [ordinaryWeight] at h <;> subst m <;> decide

theorem rearrange {q p : ℕ} (b r : Fin (q+1) → Label) (hi : Function.Injective b)
    (he : used b = used r) (V : Submodule ℂ (P q)) (hr : det p r ∈ V) :
    det p b ∈ V := by
  have hh (i) : ∃ j, b i = r j := by
    have hm : b i ∈ used r := he ▸ Finset.mem_image_of_mem b (Finset.mem_univ i)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
    exact ⟨j,hj.symm⟩
  choose f hf using hh
  have hinj : Function.Injective f := fun i j hij =>
    hi ((hf i).trans ((congrArg r hij).trans (hf j).symm))
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  rw [det,show b = r ∘ σ from funext hf,← Function.comp_assoc,localDet_row_perm]
  exact V.smul_mem _ hr

end FQHEResearch.JainA09Rows
