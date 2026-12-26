import FQHEResearch.JainA02Eq15Terminal
import FQHEResearch.JainA02RestrictionOrbit
import FQHEResearch.JainA02SupportSymmetry

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02CanonicalGrouping
open FQHEResearch.JainA02MaximalGrouping
open FQHEResearch.JainA02Eq15Degree
open FQHEResearch.JainA02Eq15Terminal
open FQHEResearch.JainA02RestrictionOrbit
open FQHEResearch.JainA02SupportSymmetry
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02Eq15Product

def terminalShape {k : ℕ} (h : ℕ) (g : Fin k→Fin k) : Prop :=
  (active g).card=h+1 ∧ ∃ a∈active g,size g a=k-h ∧ ∀ b∈active g,b≠a→size g b=1

/-- Fixed canonical representative, selected solely by k,h.
No physical polynomial enters the choice. Empty impossible
cases are totalized to identity and never used by the detector. -/
noncomputable def canonicalGrouping (k h : ℕ) : Fin k→Fin k := by
  classical
  exact if hE : ∃ g : Fin k→Fin k,terminalShape h g then Classical.choose hE else id

theorem canonical_shape {k h : ℕ} (hE : ∃ g : Fin k→Fin k,terminalShape h g) :
    terminalShape h (canonicalGrouping k h) := by
  unfold canonicalGrouping
  rw [dif_pos hE]
  exact Classical.choose_spec hE

/-- A terminal shape's score depends only on k,h, not its
label choices. Therefore a same-shape nonzero restriction
is also maximal. -/
theorem terminal_score {k h : ℕ} (g : Fin k→Fin k) (hg : terminalShape h g) :
    score g=(k-h)^2+h := by
  classical
  obtain ⟨hc,i,hi,hsize,hrest⟩ := hg
  unfold score
  have hs : (∑ a,size g a^2)=∑ a∈active g,size g a^2 := by
    unfold active
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hp : 0<size g a
    · simp [hp]
    · have hz : size g a=0 := by omega
      simp [hp,hz]
  rw [hs,← Finset.sum_erase_add (s:=active g) (f:=fun a=>size g a^2) hi,hsize]
  have hr : (∑ j∈(active g).erase i,size g j^2)=h := by
    calc
      _ = ∑ _j∈(active g).erase i,1 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hrest j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1]
        simp
      _ = h := by simp [Finset.card_erase_of_mem hi,hc]
  rw [hr,add_comm]

/-- Swap two members of one subset keeps it invariant. -/
theorem swap_mem_subset {I : Type*} [DecidableEq I] (S : Finset I) (a b : I)
    (ha : a∈S) (hb : b∈S) :
    S.map (Equiv.swap a b).toEmbedding=S := by
  classical
  ext i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j,hj,hji⟩
    change Equiv.swap a b j=i at hji
    rw [← hji]
    by_cases hj1 : j=a
    · subst j; simpa using hb
    · by_cases hj2 : j=b
      · subst j; simpa using ha
      · rwa [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  · intro hi
    refine ⟨Equiv.swap a b i,?_,by simp⟩
    by_cases hi1 : i=a
    · subst i; simpa using hb
    · by_cases hi2 : i=b
      · subst i; simpa using ha
      · rwa [Equiv.swap_apply_of_ne_of_ne hi1 hi2]

/-- Permute actual target labels to match both the active
subset and the distinguished largest group of two terminal
shapes, then all their fiber sizes agree. -/
theorem terminal_label_perm {k h : ℕ} (g g' : Fin k→Fin k)
    (hg : terminalShape h g) (hg' : terminalShape h g') :
    ∃ σ : Equiv.Perm (Fin k),∀ a,size (σ∘g) a=size g' a := by
  classical
  obtain ⟨hc,i,hi,hsi,hri⟩ := hg
  obtain ⟨hc',j,hj,hsj,hrj⟩ := hg'
  obtain ⟨σ₀,hσ₀⟩ := perm_same_card (active g) (active g') (hc.trans hc'.symm)
  have hσi : σ₀ i∈active g' := by rw [← hσ₀]; exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
  let σ : Equiv.Perm (Fin k) := σ₀.trans (Equiv.swap (σ₀ i) j)
  have hσij : σ i=j := by simp [σ]
  have hσset : (active g).map σ.toEmbedding=active g' := by
    change (active g).map (σ₀.toEmbedding.trans (Equiv.swap (σ₀ i) j).toEmbedding)=_
    rw [← Finset.map_map,hσ₀,swap_mem_subset (active g') _ _ hσi hj]
  refine ⟨σ,?_⟩
  intro a
  let b:=σ.symm a
  have he : size (σ∘g) a=size g b := by
    unfold size fiber
    congr 1
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
    have hEq : σ (g x)=a↔g x=b := by
      constructor
      · intro h; apply σ.injective; rw [h]; exact (σ.apply_symm_apply a).symm
      · intro h; rw [h]; exact σ.apply_symm_apply a
    simp [hEq]
  rw [he]
  by_cases ha : a=j
  · subst a
    have hb : b=i := by apply σ.injective; rw [hσij]; exact σ.apply_symm_apply j
    rw [hb,hsi,hsj]
  · have hb : b≠i := by intro h; apply ha; rw [← hσij,← h]; exact (σ.apply_symm_apply a).symm
    have hmem : b∈active g↔a∈active g' := by
      rw [← hσset]
      constructor
      · intro hb; exact Finset.mem_map.mpr ⟨b,hb,σ.apply_symm_apply a⟩
      · intro ha
        obtain ⟨x,hx,hxa⟩ := Finset.mem_map.mp ha
        have he : x=b := σ.injective (hxa.trans (σ.apply_symm_apply a).symm)
        rwa [← he]
    by_cases haa : a∈active g'
    · rw [hri b (hmem.mpr haa) hb,hrj a haa ha]
    · have h1 : size g' a=0 := by
        by_cases hn : size g' a=0
        · exact hn
        · exact False.elim (haa (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero hn⟩))
      have h2 : size g b=0 := by
        by_cases hn : size g b=0
        · exact hn
        · exact False.elim (haa (hmem.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero hn⟩)))
      rw [h1,h2]

/-- Actual equal-fiber restrictions of a center-symmetric
polynomial agree, preserving unrelated singleton variables. -/
theorem center_equal_fiber {k s : ℕ} (P : RPoly k s)
    (hP : ∀ σ : Equiv.Perm (Fin k),MvPolynomial.rename (Sum.map σ id) P=P)
    (g g' : Fin k→Fin k) (h : ∀ a,size g a=size g' a) :
    restriction g P=restriction g' P := by
  classical
  have hc (a : Fin k) : Fintype.card {i : Fin k//g i=a}=Fintype.card {i : Fin k//g' i=a} := by
    simpa [Fintype.card_subtype,size,fiber] using h a
  let σ:=fiberPermutation g g' hc
  have hσ := fiberPermutation_commutes g g' hc
  have he : Sum.map g id=(Sum.map g' (id : Fin s→Fin s))∘(Sum.map σ id) := by
    funext i
    cases i with
    | inl i=> change Sum.inl (g i)=Sum.inl (g' (σ i)); rw [← hσ]; rfl
    | inr i=>rfl
  unfold restriction
  rw [he,← MvPolynomial.rename_rename,hP]

/-- Canonical terminal grouping is nonzero and shares maximal
score whenever the actual maximal grouping has the unique
shape. No assumed physical rank-one map. -/
theorem canonical_grouping_nonzero {k s h : ℕ} (P : RPoly k s)
    (hP : ∀ σ : Equiv.Perm (Fin k),MvPolynomial.rename (Sum.map σ id) P=P)
    (g : Fin k→Fin k) (hg : terminalShape h g) (hG : restriction g P≠0)
    (hmax : ∀ g',restriction g' P≠0→score g'≤score g) :
    restriction (canonicalGrouping k h) P≠0 ∧
    ∀ g',restriction g' P≠0→score g'≤score (canonicalGrouping k h) := by
  classical
  let g₀ := canonicalGrouping k h
  have hg₀ : terminalShape h g₀ := canonical_shape ⟨g,hg⟩
  obtain ⟨σ,hσ⟩ := terminal_label_perm g g₀ hg hg₀
  have he := center_equal_fiber P hP (σ∘g) g₀ hσ
  have hrename : restriction (σ∘g) P=MvPolynomial.rename (Sum.map σ id) (restriction g P) := by
    unfold restriction
    rw [MvPolynomial.rename_rename]
    have hmap : Sum.map (σ∘g) (id:Fin s→Fin s) = Sum.map σ id ∘ Sum.map g id := by
      funext i
      cases i <;> rfl
    rw [hmap]
  have hn : restriction g₀ P≠0 := by
    rw [← he,hrename]
    intro hz
    apply hG
    apply (MvPolynomial.renameEquiv ℂ (Equiv.sumCongr σ (Equiv.refl (Fin s)))).injective
    simpa [MvPolynomial.renameEquiv_apply] using hz
  refine ⟨hn,?_⟩
  intro g' hG'
  rw [terminal_score g₀ hg₀,← terminal_score g hg]
  exact hmax g' hG'

end FQHEResearch.JainA02CanonicalGrouping
