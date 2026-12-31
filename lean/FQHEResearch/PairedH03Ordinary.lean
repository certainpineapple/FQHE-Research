import FQHEResearch.PairedH03GraphGrade
import FQHEResearch.PairedH03GraphLead

/-! The ordinary graph lift. Both alphabets are explicit input
variables and all labelings of the disk particles are averaged. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}

def blueSet (a b : ℕ) : Finset (PairVar a b) := univ.image Sum.inr

@[simp] theorem blueSet_card (a b : ℕ) : (blueSet a b).card = b := by
  rw [blueSet,card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_fin]

@[simp] theorem blue_left (i : Fin a) : Sum.inl i ∉ blueSet a b := by simp [blueSet]
@[simp] theorem blue_right (i : Fin b) : Sum.inr i ∈ blueSet a b := by simp [blueSet]

def tagVars (e : Coloring N a b) (i : PairVar a b) : P N := X (e.symm i)

def directed (t : ℂ) (e : Coloring N a b) :=
  paint (C (t/2-1)) (tagVars e) univ (blueSet a b)

def regularTerm (t : ℂ) (e : Coloring N a b) (Q : Poly (PairVar a b)) :=
  directed t e * rename e.symm Q

def ordinary (N : ℕ) (t : ℂ) (Q : Poly (PairVar a b)) :=
  ∑ e : Coloring N a b, regularTerm t e Q

def ordinaryMap (N : ℕ) (t : ℂ) (a b : ℕ) : Poly (PairVar a b) →ₗ[ℂ] P N where
  toFun := ordinary N t
  map_add' := by intros; simp [ordinary,regularTerm,mul_add,sum_add_distrib]
  map_smul' := by intros; simp [ordinary,regularTerm,mul_smul_comm,smul_sum]

theorem ordinary_sym (Q : Poly (PairVar a b)) (σ : Equiv.Perm (Fin (N+1))) :
    rename σ (ordinary N t Q) = ordinary N t Q := by
  rw [ordinary,map_sum]
  refine sum_bij' (fun e _ => σ.symm.trans e) (fun e _ => σ.trans e)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro e _
    ext i
    simp
  · intro e _
    ext i
    simp
  intro e _
  rw [regularTerm,regularTerm,map_mul,rename_rename,directed,directed]
  have he : ((rename (R:=ℂ) σ).toRingHom ∘ tagVars e) = tagVars (σ.symm.trans e) := by
    funext i
    simp [tagVars]
  have hh := paint_map (U:=univ) (B:=blueSet a b)
    (rename (R:=ℂ) σ).toRingHom (C (t/2-1)) (tagVars e)
  rw [he] at hh
  refine congrArg (fun z => z * rename (σ ∘ e.symm) Q) ?_
  simpa using hh

theorem ordinary_grade {n : ℕ} {Q : Poly (PairVar a b)} (hQ : IsHomogeneous Q n) :
    IsHomogeneous (ordinary N t Q) (Graph.cost (a+b) b + n) := by
  apply homog_sum
  intro e _
  have hc : (univ : Finset (PairVar a b)).card = a+b := by simp [PairVar]
  have hg := paint_grade (x:=tagVars e) (fun _ => isHomogeneous_X _ _) (t/2-1)
    (subset_univ (blueSet a b))
  rw [hc,blueSet_card] at hg
  exact hg.mul hQ.rename_isHomogeneous

theorem together_map (e : Coloring N a b) (S : Finset (Fin (N+1))) (o : Fin (N+1)) :
    together (relativeIdeal o S 1) (tagVars e) (S.map e.toEmbedding) := by
  rintro i hi k hk
  obtain ⟨r,hr,rfl⟩ := mem_map.mp hi
  obtain ⟨s,hs,rfl⟩ := mem_map.mp hk
  simpa [tagVars] using gap_mem (o:=o) hr hs

end FQHEResearch.PairedH03
