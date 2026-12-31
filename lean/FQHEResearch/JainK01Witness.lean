import FQHEResearch.JainK01Shell
import FQHEResearch.JainK01Integer
import FQHEResearch.JainK01Numbers

/-! Paper II, Appendix A2. Transport integer witnesses to the
physical projected state, independently of shell ordering. -/

open Equiv
namespace FQHEResearch.JainK01Witness
open FQHEResearch
open JainA02RelativeIdeal JainA02PhysicalDelta JainA08Orbit
open JainK01Tensor JainK01Rows JainK01Sphere JainK01Projection JainK01Shell
open JainK01Alternant JainK01Expansion JainK01Exact JainK01Numbers JainK01Integer

variable {N n m : ℕ}

def label (z : ℕ) : Label := (z / 3, ⟨z%3,by omega⟩)

theorem cast_ordinary (z : ℕ) : castRow ordinaryZ z = ordinary (label z) := by
  funext b x
  simp [castRow,ordinaryZ,ordinary,label,fall,apply_ite Int.cast]

theorem cast_projected (M z : ℕ) :
    castRow (projectedZ M) z = shift (z / 3) (projected M (label z).2) := by
  funext b x
  simp [castRow,projectedZ,projected,shift,label,weight,apply_ite Int.cast]

theorem select_range (m : ℕ) : select (List.range m) m = Fin.val := by
  funext i
  simp [select,JainK01Exact.get,List.getElem?_eq_getElem (show i.val < (List.range m).length by simp)]

theorem six :
    triple (ordinary ∘ label ∘ select sixRows 6) Fin.val Fin.val (select firstSix 6) =
      407952 := by
  have h := contract_eq ordinaryZ firstSix sixRows (List.range 6) (List.range 6)
  rw [six_value,show firstSix.length = 6 from rfl,select_range,
    show castRow ordinaryZ = ordinary ∘ label from funext cast_ordinary] at h
  norm_num at h
  exact h.symm

theorem permute_rows (R : Fin m → MatrixRow) (a b x : Fin m → ℕ)
    (τ : Perm (Fin m)) :
    triple (R ∘ τ) a b x = character 2 τ * triple R a b x := by
  rw [triple,triple,Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Equiv.coe_mulLeft,character_mul,← mul_assoc,character_square,one_mul]
  rfl

theorem wave_ne (s s₀ : Shell N n) (hn : 3 ≤ n) (x : Exp N)
    (h : triple (shellRow (flux n 2) ∘ s₀) Fin.val Fin.val x ≠ 0) :
    wave s 2 ≠ 0 := by
  let τ : Perm (Index N) := s₀.trans s.symm
  have he : shellRow (flux n 2) ∘ s₀ = (shellRow (flux n 2) ∘ s) ∘ τ := by
    funext i
    simp [τ]
  rw [he,permute_rows,← slater_expansion,← physical_projected s hn] at h
  intro hz
  simp [hz] at h

end FQHEResearch.JainK01Witness
