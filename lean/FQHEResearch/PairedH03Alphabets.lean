import FQHEResearch.PairedH03Coordinates
import FQHEResearch.PairedH03Symmetry

/-! Two and three alphabets, as used in (R.16) and (R.17). -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial

abbrev PairVar (a s : ℕ) := Fin a ⊕ Fin s
abbrev TripleVar (a l v : ℕ) := Fin a ⊕ PairVar l v

def twoGen (a s : ℕ) := extend a (elementary s)
def twoWt (a s : ℕ) := Sum.elim (block a) (block s)
def threeGen (a l v : ℕ) := extend a (twoGen l v)
def threeWt (a l v : ℕ) := Sum.elim (block a) (twoWt l v)

def separate {a s : ℕ} (p : Poly (PairVar a s)) :=
  (∀ σ : Equiv.Perm (Fin a), rename (Sum.map σ id) p = p) ∧
    ∀ σ : Equiv.Perm (Fin s), rename (Sum.map id σ) p = p

def triple {a l v : ℕ} (p : Poly (TripleVar a l v)) :=
  (∀ σ : Equiv.Perm (Fin a), rename (Sum.map σ id) p = p) ∧
  (∀ σ : Equiv.Perm (Fin l), rename (Sum.map id (Sum.map σ id)) p = p) ∧
    ∀ σ : Equiv.Perm (Fin v), rename (Sum.map id (Sum.map id σ)) p = p

theorem two_image {a s : ℕ} (p : Poly (PairVar a s)) :
    InImage (twoGen a s) p ↔ separate p := by
  let D : Set (Fin s → Fin s) := Set.range (fun e : Equiv.Perm (Fin s) => ⇑e)
  have h (q : Poly (Fin s)) : InImage (elementary s) q ↔ ∀ f ∈ D, rename f q = q := by
    rw [show InImage (elementary s) q ↔ q.IsSymmetric from symEval_iff s q]
    simp only [D, Set.forall_mem_range,IsSymmetric]
  simpa only [D,Set.forall_mem_range] using extend_iff a (elementary s) D h p

theorem three_image {a l v : ℕ} (p : Poly (TripleVar a l v)) :
    InImage (threeGen a l v) p ↔ triple p := by
  let D : Set (PairVar l v → PairVar l v) :=
    Set.range (fun σ : Equiv.Perm (Fin l) => Sum.map σ id) ∪
      Set.range (fun σ : Equiv.Perm (Fin v) => Sum.map id σ)
  have hu {X : Type} (A B : Set X) (P : X → Prop) :
      (∀ f ∈ A ∪ B, P f) ↔ (∀ f ∈ A, P f) ∧ ∀ f ∈ B, P f :=
    ⟨fun h => ⟨fun f hf => h f (Or.inl hf),fun f hf => h f (Or.inr hf)⟩,
      fun h f hf => Or.elim hf (h.1 f) (h.2 f)⟩
  have h (q : Poly (PairVar l v)) : InImage (twoGen l v) q ↔ ∀ f ∈ D, rename f q = q := by
    rw [two_image]
    simp only [D, hu, Set.forall_mem_range,separate]
  simpa only [D,hu,Set.forall_mem_range] using extend_iff a (twoGen l v) D h p

theorem two_inj (a s : ℕ) : Function.Injective (aeval (R:=ℂ) (twoGen a s)) :=
  extend_inj a (g:=elementary s) (symEval_inj s ℂ)

theorem two_homogeneous (a s : ℕ) (i : PairVar a s) :
    IsHomogeneous (twoGen a s i) (twoWt a s i) := by
  cases i with
  | inl i => exact (homog_esymm (I:=Fin a) (i.val+1)).rename_isHomogeneous
  | inr i => exact (homog_esymm (I:=Fin s) (i.val+1)).rename_isHomogeneous

theorem three_homogeneous (a l v : ℕ) (i : TripleVar a l v) :
    IsHomogeneous (threeGen a l v i) (threeWt a l v i) := by
  cases i with
  | inl i => exact (homog_esymm (I:=Fin a) (i.val+1)).rename_isHomogeneous
  | inr i => exact (two_homogeneous l v i).rename_isHomogeneous

end FQHEResearch.PairedH03
