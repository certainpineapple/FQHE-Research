import FQHEResearch.JainProjectedCoefficient
import FQHEResearch.JainSaturatedDegree

open scoped BigOperators

namespace FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainPrefixSaturation
open FQHEResearch.JainRowSaturation
open FQHEResearch.JainSaturatedDegree

theorem exponentLabel_injective (n : ℕ) :
    Function.Injective (exponentLabel (n:=n)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c
  · apply Prod.ext
    · apply Fin.ext
      change i.val = j.val
      change 2*i.val+0=2*j.val+0 at h
      omega
    · rfl
  · change 2*i.val+0=2*j.val+1 at h
    omega
  · change 2*i.val+1=2*j.val+0 at h
    omega
  · apply Prod.ext
    · apply Fin.ext
      change i.val = j.val
      change 2*i.val+1=2*j.val+1 at h
      omega
    · rfl

/-- Actual sorted row index: the two endpoint labels occur once,
and every internal shifted displacement occurs twice. -/
def sortedRowIndex {n : ℕ} (r : Fin n × Bool) : ℕ :=
  if r.2 then
    if r.1.val+1=n then 2*n-1 else 2*(r.1.val+1)
  else
    if r.1.val=0 then 0 else 2*r.1.val-1

theorem sortedRowIndex_injective (n : ℕ) :
    Function.Injective (sortedRowIndex (n:=n)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c
  · apply Prod.ext
    · apply Fin.ext
      change i.val = j.val
      change (if i.val=0 then 0 else 2*i.val-1)=(if j.val=0 then 0 else 2*j.val-1) at h
      split_ifs at h <;> omega
    · rfl
  · change (if i.val=0 then 0 else 2*i.val-1)=(if j.val+1=n then 2*n-1 else 2*(j.val+1)) at h
    split_ifs at h <;> omega
  · change (if i.val+1=n then 2*n-1 else 2*(i.val+1))=(if j.val=0 then 0 else 2*j.val-1) at h
    split_ifs at h <;> omega
  · apply Prod.ext
    · apply Fin.ext
      change i.val = j.val
      change (if i.val+1=n then 2*n-1 else 2*(i.val+1))=(if j.val+1=n then 2*n-1 else 2*(j.val+1)) at h
      split_ifs at h <;> omega
    · rfl

theorem sortedRowIndex_weight {n : ℕ} (r : Fin n × Bool) :
    shiftedRow (sortedRowIndex r)=(rowLabel r).val := by
  rcases r with ⟨i,b⟩
  have hi := i.isLt
  cases b
  · change ((if i.val=0 then 0 else 2*i.val-1)+1)/2=i.val+0
    split_ifs <;> omega
  · change ((if i.val+1=n then 2*n-1 else 2*(i.val+1))+1)/2=i.val+1
    split_ifs <;> omega

def prefixEmbed {n j : ℕ} (h : j≤n) : (Fin j × Bool) ↪ (Fin n × Bool) :=
  ⟨fun i => (Fin.castLE h i.1,i.2),by
    intro i k he
    change (Fin.castLE h i.1,i.2)=(Fin.castLE h k.1,k.2) at he
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun z : Fin n × Bool => z.1.val) he
    · exact congrArg (fun z : Fin n × Bool => z.2) he⟩

def exponentPrefixSet {n j : ℕ} (h : j≤n) (π : Equiv.Perm (Fin n × Bool)) : Finset ℕ :=
  Finset.univ.map
    ⟨fun c : Fin j × Bool => exponentLabel (π (prefixEmbed h c)),
      fun _ _ e => (prefixEmbed h).injective (π.injective (exponentLabel_injective n e))⟩

def rowPrefixSet {n j : ℕ} (h : j≤n) (σ : Equiv.Perm (Fin n × Bool)) : Finset ℕ :=
  Finset.univ.map
    ⟨fun c : Fin j × Bool => sortedRowIndex (σ (prefixEmbed h c)),
      fun _ _ e => (prefixEmbed h).injective (σ.injective (sortedRowIndex_injective n e))⟩

theorem exponentPrefixSet_card {n j : ℕ} (h : j≤n) (π : Equiv.Perm (Fin n × Bool)) :
    (exponentPrefixSet h π).card=2*j := by
  simp [exponentPrefixSet,Nat.mul_comm]

theorem rowPrefixSet_card {n j : ℕ} (h : j≤n) (σ : Equiv.Perm (Fin n × Bool)) :
    (rowPrefixSet h σ).card=2*j := by
  simp [rowPrefixSet,Nat.mul_comm]

theorem exponentPrefixSet_sum {n j : ℕ} (h : j≤n) (π : Equiv.Perm (Fin n × Bool)) :
    (∑ a ∈ exponentPrefixSet h π,a) =
      ∑ c : Fin j × Bool,exponentLabel (π (prefixEmbed h c)) := by
  simp [exponentPrefixSet,Finset.sum_map]

theorem rowPrefixSet_sum {n j : ℕ} (h : j≤n) (σ : Equiv.Perm (Fin n × Bool)) :
    (∑ a ∈ rowPrefixSet h σ,shiftedRow a) =
      ∑ c : Fin j × Bool,(rowLabel (σ (prefixEmbed h c))).val := by
  simp [rowPrefixSet,Finset.sum_map,sortedRowIndex_weight]

/-- Actual matching term of the projected polynomial with fixed
even-prefix root degree: every Vandermonde copy and Slater row
prefix is forced to attain its minimum. Both sides are actual
permutation prefix sets, not assumptions of pair preservation. -/
theorem matched_prefix_saturation {n q j : ℕ} (hq : 1≤q) (hj : j≤n)
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (σ : Equiv.Perm (Fin n × Bool))
    (m : Fin n × Bool → ℕ) (hmatch : ∀ i,shiftedOutput π σ i=m i)
    (hroot : (∑ c : Fin j × Bool,m (prefixEmbed hj c))=rootAdjusted q j) :
    (∀ f,exponentPrefixSet hj (π f)=Finset.range (2*j)) ∧
      (∑ i ∈ Finset.range (2*j),shiftedRow i)=
        ∑ i ∈ rowPrefixSet hj σ,shiftedRow i := by
  apply rootAdjusted_forces_saturation q j hq
  · intro f
    exact exponentPrefixSet_card hj (π f)
  · exact rowPrefixSet_card hj σ
  · simp_rw [exponentPrefixSet_sum,rowPrefixSet_sum]
    calc
      _ = ∑ c : Fin j × Bool,shiftedOutput π σ (prefixEmbed hj c) := by
        simp only [shiftedOutput,inputExponent,Finset.sum_add_distrib]
        rw [Finset.sum_comm]
      _ = _ := by simpa only [hmatch] using hroot

/-- If every even electronic prefix has the root total, every
Vandermonde permutation in any contributing term preserves each
pair's two actual label positions. This is the global hypothesis
needed by JainVandermondePairSum. -/
theorem matched_vandermonde_pair_preserving {n q : ℕ} (hq : 1≤q)
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (σ : Equiv.Perm (Fin n × Bool))
    (m : Fin n × Bool → ℕ) (hmatch : ∀ i,shiftedOutput π σ i=m i)
    (hroot : ∀ j (hj : j≤n),
      (∑ c : Fin j × Bool,m (prefixEmbed hj c))=rootAdjusted q j) :
    ∀ f (i : Fin n) (b : Bool),(π f (i,b)).1=i := by
  intro f i b
  have hj : i.val≤n := i.isLt.le
  have hjs : i.val+1≤n := i.isLt
  have hlow := (matched_prefix_saturation hq hj π σ m hmatch (hroot _ hj)).1 f
  have hhigh := (matched_prefix_saturation hq hjs π σ m hmatch (hroot _ hjs)).1 f
  let c : Fin (i.val+1) × Bool := (⟨i.val,by omega⟩,b)
  have hc : exponentLabel (π f (i,b))∈exponentPrefixSet hjs (π f) := by
    apply Finset.mem_map.mpr
    exact ⟨c,Finset.mem_univ _,rfl⟩
  rw [hhigh] at hc
  have hlt := Finset.mem_range.mp hc
  have hnot : exponentLabel (π f (i,b))∉Finset.range (2*i.val) := by
    intro he
    rw [← hlow] at he
    obtain ⟨d,_,hd⟩ := Finset.mem_map.mp he
    change exponentLabel (π f (prefixEmbed hj d))=exponentLabel (π f (i,b)) at hd
    have hde := (π f).injective (exponentLabel_injective n hd)
    have hv := congrArg (fun z : Fin n × Bool => z.1.val) hde
    have hh := d.1.isLt
    change d.1.val=i.val at hv
    omega
  have hge := Nat.le_of_not_gt (fun h => hnot (Finset.mem_range.mpr h))
  apply Fin.ext
  cases h : (π f (i,b)).2 <;> simp [exponentLabel,h] at hlt hge <;> omega

end FQHEResearch.JainElectronicSaturation
