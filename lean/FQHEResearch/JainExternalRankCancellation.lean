import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FQHEResearch.JainExternalRankCancellation

variable {I R : Type*} [CommRing R] [IsDomain R]

/-- A common nonzero external factor cannot create a new
internal coefficient direction. Rank one is preserved without
dividing in the exterior polynomial ring. -/
theorem cancel_rankOne (C : ℝ→+*R) (H A : R) (hH : H≠0)
    (u : I→ℝ) (P : I→R) (i0 : I) (hu : u i0≠0)
    (h : ∀ i,H*P i=C (u i)*A) :
    ∃ A' : R,∀ i,P i=C (u i)*A' := by
  let A' := C (1/u i0)*P i0
  have ha : H*A'=A := by
    unfold A'
    calc
      _ = C (1/u i0)*(H*P i0) := by ring
      _ = C (1/u i0)*C (u i0)*A := by rw [h i0,mul_assoc]
      _ = A := by
        rw [← map_mul,show (1/u i0)*u i0=1 by field_simp [hu],map_one,one_mul]
  refine ⟨A',?_⟩
  intro i
  apply mul_left_cancel₀ hH
  rw [h i,← ha]
  ring

/-- Two-pivot algebraic cancellation. If H times every actual
coefficient polynomial belongs to the two common directions,
then the actual coefficient polynomials already do. No
fraction-field exterior division or rank premise is assumed;
the two pivot directions are exactly recovered as linear
combinations of the actual undivided coefficient polynomials. -/
theorem cancel_rankTwo (C : ℝ→+*R) (H A B : R) (hH : H≠0)
    (u v : I→ℝ) (P : I→R) (i0 i1 : I)
    (ht : u i0*v i1-u i1*v i0≠0)
    (h : ∀ i,H*P i=C (u i)*A+C (v i)*B) :
    ∃ A' B' : R,∀ i,P i=C (u i)*A'+C (v i)*B' := by
  let t := u i0*v i1-u i1*v i0
  let x := v i1/t
  let y := -v i0/t
  let z := -u i1/t
  let w := u i0/t
  let A' := C x*P i0+C y*P i1
  let B' := C z*P i0+C w*P i1
  have hx0 : x*u i0+y*u i1=1 := by
    dsimp [x,y,t]
    field_simp [ht]
    <;> ring
  have hx1 : x*v i0+y*v i1=0 := by
    dsimp [x,y,t]
    field_simp [ht]
    <;> ring
  have hz0 : z*u i0+w*u i1=0 := by
    dsimp [z,w,t]
    field_simp [ht]
    <;> ring
  have hz1 : z*v i0+w*v i1=1 := by
    dsimp [z,w,t]
    field_simp [ht]
    <;> ring
  have ha : H*A'=A := by
    unfold A'
    calc
      _ = C x*(H*P i0)+C y*(H*P i1) := by ring
      _ = C x*(C (u i0)*A+C (v i0)*B)+C y*(C (u i1)*A+C (v i1)*B) := by
        rw [h i0,h i1]
      _ = C (x*u i0+y*u i1)*A+C (x*v i0+y*v i1)*B := by
        simp only [map_add,map_mul]
        ring
      _ = A := by rw [hx0,hx1,map_one,map_zero,one_mul,zero_mul,add_zero]
  have hb : H*B'=B := by
    unfold B'
    calc
      _ = C z*(H*P i0)+C w*(H*P i1) := by ring
      _ = C z*(C (u i0)*A+C (v i0)*B)+C w*(C (u i1)*A+C (v i1)*B) := by
        rw [h i0,h i1]
      _ = C (z*u i0+w*u i1)*A+C (z*v i0+w*v i1)*B := by
        simp only [map_add,map_mul]
        ring
      _ = B := by rw [hz0,hz1,map_zero,map_one,zero_mul,one_mul,zero_add]
  refine ⟨A',B',?_⟩
  intro i
  apply mul_left_cancel₀ hH
  calc
    _ = C (u i)*A+C (v i)*B := h i
    _ = C (u i)*(H*A')+C (v i)*(H*B') := by rw [ha,hb]
    _ = H*(C (u i)*A'+C (v i)*B') := by ring

/-- Degenerate no-pivot case: the same cancellation statement
still holds (rank is one or zero). Thus the result does not
need to assume the two common directions are independent. -/
theorem cancel_rankAtMostTwo (C : ℝ→+*R) (H A B : R) (hH : H≠0)
    (u v : I→ℝ) (P : I→R)
    (h : ∀ i,H*P i=C (u i)*A+C (v i)*B) :
    ∃ A' B' : R,∀ i,P i=C (u i)*A'+C (v i)*B' := by
  classical
  by_cases hp : ∃ i j,u i*v j-u j*v i≠0
  · obtain ⟨i,j,hij⟩ := hp
    exact cancel_rankTwo C H A B hH u v P i j hij h
  · by_cases hu : ∃ i,u i≠0
    · obtain ⟨i0,hi0⟩ := hu
      let z := v i0/u i0
      have hv (i : I) : v i=z*u i := by
        have hz : u i0*v i-u i*v i0=0 := by
          by_contra hn
          exact hp ⟨i0,i,hn⟩
        dsimp [z]
        field_simp [hi0]
        linarith
      have hh (i : I) : H*P i=C (u i)*(A+C z*B) := by
        rw [h i,hv i,map_mul]
        ring
      obtain ⟨A',ha⟩ := cancel_rankOne C H (A+C z*B) hH u P i0 hi0 hh
      exact ⟨A',0,fun i=>by rw [ha i,mul_zero,add_zero]⟩
    · have hu0 : ∀ i,u i=0 := by
        intro i
        by_contra hne
        exact hu ⟨i,hne⟩
      by_cases hv : ∃ i,v i≠0
      · obtain ⟨i0,hi0⟩ := hv
        have hh (i : I) : H*P i=C (v i)*B := by rw [h i,hu0 i,map_zero,zero_mul,zero_add]
        obtain ⟨B',hb⟩ := cancel_rankOne C H B hH v P i0 hi0 hh
        exact ⟨0,B',fun i=>by rw [hb i,mul_zero,zero_add]⟩
      · have hv0 : ∀ i,v i=0 := by
          intro i
          by_contra hne
          exact hv ⟨i,hne⟩
        refine ⟨0,0,?_⟩
        intro i
        have hi := h i
        rw [hu0 i,hv0 i,map_zero,zero_mul,zero_mul,zero_add] at hi
        have hz := (mul_eq_zero.mp hi).resolve_left hH
        rw [hz,mul_zero,mul_zero,zero_add]

end FQHEResearch.JainExternalRankCancellation
