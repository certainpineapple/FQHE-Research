import FQHEResearch.JainA02ShiftBinomialActual
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Pi

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02MaximalGrouping
open FQHEResearch.JainA02BinomialVanishing

/-- A grouping is an actual finite map assigning center labels.
Empty labels are allowed so splits with u=0 or u=A+B are
represented exactly. We may maximize sum of squares instead
of sorted lex order: every forbidden split strictly increases
this score, which is the only property used by Eq15. -/
def fiber {k : ℕ} (g : Fin k→Fin k) (a : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun i=>g i=a)

def size {k : ℕ} (g : Fin k→Fin k) (a : Fin k) : ℕ := (fiber g a).card
def score {k : ℕ} (g : Fin k→Fin k) : ℕ := ∑ a,(size g a)^2

noncomputable def restriction {k s : ℕ} (g : Fin k→Fin k)
    (P : MvPolynomial (Fin k⊕Fin s) ℂ) : MvPolynomial (Fin k⊕Fin s) ℂ :=
  MvPolynomial.rename (Sum.map g id) P

theorem restriction_id {k s : ℕ} (P : MvPolynomial (Fin k⊕Fin s) ℂ) :
    restriction id P=P := by
  unfold restriction
  have h : Sum.map (id : Fin k→Fin k) (id : Fin s→Fin s)=id := by funext i; cases i <;> rfl
  rw [h,MvPolynomial.rename_id]
  rfl

theorem maximal_grouping_exists {k s : ℕ} (P : MvPolynomial (Fin k⊕Fin s) ℂ)
    (hP : P≠0) :
    ∃ g : Fin k→Fin k,restriction g P≠0 ∧
      ∀ g',restriction g' P≠0→score g'≤score g := by
  classical
  let T := (Finset.univ : Finset (Fin k→Fin k)).filter (fun g=>restriction g P≠0)
  have hT : T.Nonempty := ⟨id,by simp [T,restriction_id,hP]⟩
  obtain ⟨g,hg,hmax⟩ := Finset.exists_max_image T score hT
  exact ⟨g,(Finset.mem_filter.mp hg).2,fun g' hg'=>hmax g' (by simp [T,hg'])⟩

/-- Move precisely the chosen subset U into group b and the
remaining union into group a; all other groups are unchanged. -/
def resplit {k : ℕ} (g : Fin k→Fin k) (a b : Fin k) (U : Finset (Fin k)) :
    Fin k→Fin k :=
  fun i=>if g i=a∨g i=b then if i∈U then b else a else g i

theorem fibers_disjoint {k : ℕ} (g : Fin k→Fin k) (a b : Fin k) (hne : a≠b) :
    Disjoint (fiber g a) (fiber g b) := by
  classical
  rw [Finset.disjoint_left]
  intro i ha hb
  have ha' : g i=a := (Finset.mem_filter.mp ha).2
  have hb' : g i=b := (Finset.mem_filter.mp hb).2
  exact hne (ha'.symm.trans hb')

theorem fiber_b_resplit {k : ℕ} (g : Fin k→Fin k) (a b : Fin k) (hne : a≠b)
    (U : Finset (Fin k)) (hU : U⊆fiber g a∪fiber g b) :
    fiber (resplit g a b U) b=U := by
  classical
  ext i
  constructor
  · intro hi
    have he := (Finset.mem_filter.mp hi).2
    unfold resplit at he
    by_cases hg : g i=a∨g i=b
    · by_cases hu : i∈U
      · exact hu
      · simp [hg,hu,hne] at he
    · simp [hg] at he
      exact False.elim (hg (Or.inr he))
  · intro hi
    have hh := hU hi
    have hg : g i=a∨g i=b := by simpa [fiber] using hh
    simp [fiber,resplit,hg,hi]

theorem fiber_a_resplit {k : ℕ} (g : Fin k→Fin k) (a b : Fin k) (hne : a≠b)
    (U : Finset (Fin k)) (hU : U⊆fiber g a∪fiber g b) :
    fiber (resplit g a b U) a=(fiber g a∪fiber g b)\U := by
  classical
  ext i
  simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,Finset.mem_union,resplit]
  by_cases hg : g i=a∨g i=b
  · by_cases hu : i∈U <;> simp [hg,hu,hne,Ne.symm hne]
  · simp [hg,show g i≠a from fun h=>hg (Or.inl h),show g i≠b from fun h=>hg (Or.inr h)]

theorem fiber_other_resplit {k : ℕ} (g : Fin k→Fin k) (a b c : Fin k)
    (ha : c≠a) (hb : c≠b) (U : Finset (Fin k)) :
    fiber (resplit g a b U) c=fiber g c := by
  classical
  ext i
  simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and,resplit]
  by_cases h : g i=a∨g i=b
  · by_cases hu : i∈U <;> rcases h with h|h <;> simp [h,hu,ha,Ne.symm ha,hb,Ne.symm hb]
  · simp [h]

/-- Strictly more unbalanced two-group split raises the
finite grouping score, including the fully merged cases. -/
theorem score_pair_increase (A B u : ℕ) (hAB : B≤A) (hu : u≤A+B)
    (h : u<B∨A<u) :
    A^2+B^2<(A+B-u)^2+u^2 := by
  rcases h with h|h
  · have ht : 0<B-u := by omega
    have he : A+B-u=A+(B-u) := by omega
    have hB : B=u+(B-u) := by omega
    rw [he]
    nlinarith [Nat.mul_pos ht ht, Nat.mul_le_mul_left (B-u) hAB]
  · have ht : 0<u-A := by omega
    have he : A+B-u=B-(u-A) := by omega
    have hB : B=(A+B-u)+(u-A) := by omega
    have hu' : u=A+(u-A) := by omega
    nlinarith [Nat.mul_pos ht ht, Nat.mul_le_mul_left (u-A) hAB]

/-- More-dominant split positions of the paper necessarily
give zero in an actual maximal nonzero physical restriction.
The chosen subset is arbitrary of the specified cardinality. -/
theorem maximal_resplit_zero {k s : ℕ} (P : MvPolynomial (Fin k⊕Fin s) ℂ)
    (g : Fin k→Fin k)
    (hmax : ∀ g',restriction g' P≠0→score g'≤score g)
    (a b : Fin k) (hne : a≠b) (hAB : size g b≤size g a)
    (U : Finset (Fin k)) (hU : U⊆fiber g a∪fiber g b)
    (hu : U.card∈forbiddenSplits (size g a) (size g b)) :
    restriction (resplit g a b U) P=0 := by
  classical
  let A := size g a
  let B := size g b
  have hcard : (fiber g a∪fiber g b).card=A+B := by
    rw [Finset.card_union_of_disjoint (fibers_disjoint g a b hne)]
    rfl
  have hUb : size (resplit g a b U) b=U.card := by
    unfold size; rw [fiber_b_resplit g a b hne U hU]
  have hUa : size (resplit g a b U) a=A+B-U.card := by
    unfold size
    rw [fiber_a_resplit g a b hne U hU,Finset.card_sdiff hU,hcard]
  have hu' : U.card<B∨A<U.card := by
    simp only [forbiddenSplits,Finset.mem_union,Finset.mem_range,Finset.mem_image] at hu
    rcases hu with h|⟨u,hh,he⟩
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hUle : U.card≤A+B := by rw [← hcard]; exact Finset.card_le_card hU
  have hinc := score_pair_increase A B U.card hAB hUle hu'
  have heq : ∑ c∈(Finset.univ.erase a).erase b,(size (resplit g a b U) c)^2=
      ∑ c∈(Finset.univ.erase a).erase b,(size g c)^2 := by
    apply Finset.sum_congr rfl
    intro c hc
    have hb := (Finset.mem_erase.mp hc).1
    have ha := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    unfold size
    rw [fiber_other_resplit g a b c ha hb]
  have hba : b∈Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  have hsplit (G : Fin k→Fin k) :
      (∑ c∈(Finset.univ.erase a).erase b,(size G c)^2)+(size G b)^2+(size G a)^2=score G := by
    unfold score
    rw [Finset.sum_erase_add (s:=Finset.univ.erase a) (f:=fun c=>(size G c)^2) hba,
      Finset.sum_erase_add (s:=Finset.univ) (f:=fun c=>(size G c)^2) (Finset.mem_univ a)]
  have h1 := hsplit (resplit g a b U)
  have h2 := hsplit g
  rw [heq,hUb,hUa] at h1
  change _+B^2+A^2=_ at h2
  by_contra hz
  have hh := hmax _ hz
  omega

end FQHEResearch.JainA02MaximalGrouping
