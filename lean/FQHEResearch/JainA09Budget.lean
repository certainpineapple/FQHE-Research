import Mathlib.Tactic.Linarith

/-! Paper I, §27. Strict rows of the degree budget and the
complementary bound for the exceptional eight-particle row. -/

namespace FQHEResearch.JainA09Budget

structure Shell (N M n p h : ℕ) : Prop where
  size : N+1 = 2*n
  flux : M+p+2 = 2*n*p+n+h
  pos : 1 ≤ p
  large : 4+5*h ≤ n

variable {N M n p h r w : ℕ}

private theorem monotone_cost {j u d : ℕ} (hw : 2 ≤ w) (hr : r+d ≤ u)
    (hc : w*(u-r)+2*r ≤ j*M) : w*d+2*u ≤ j*M+2*d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hw
  have he : u-r+r = u := by omega
  have hm := Nat.mul_le_mul_left k (show d ≤ u-r by omega)
  nlinarith only [he,hm,hc]

theorem five (s : Shell N M n p h) (hw : w+5 = N+1) (hr : r ≤ 10*p+1)
    (hc : w*(15*p+4-r)+2*r ≤ 5*M) : False := by
  have hs := s.size
  have hl := s.large
  have He := monotone_cost (by omega : 2 ≤ w) (by omega : r+(5*p+3) ≤ 15*p+4) hc
  have hp := congrArg (fun x : ℕ => x*p) (show w+5 = 2*n by omega)
  dsimp only at hp
  nlinarith only [He,hp,s.flux,hw,hs,hl]

theorem four (s : Shell N M n p h) (hw : w+4 = N+1) (hr : r < 6*p)
    (hc : w*(10*p+2-r)+2*r ≤ 4*M) : False := by
  have hs := s.size
  have hl := s.large
  have He := monotone_cost (by omega : 2 ≤ w) (by omega : r+(4*p+3) ≤ 10*p+2) hc
  have hp := congrArg (fun x : ℕ => x*p) (show w+4 = 2*n by omega)
  dsimp only at hp
  nlinarith only [He,hp,s.flux,hw,hs,hl,Nat.zero_le h]

theorem three (s : Shell N M n p h) (hw : w+3 = N+1) (hr : r < 3*p-1)
    (hc : w*(6*p-r)+2*r ≤ 3*M) (hspec : w = 5 → w*(6*p-r)+2*(10*p+1) ≤ w*M) :
    False := by
  have hs := s.size
  have hl := s.large
  have He := monotone_cost (by omega : 2 ≤ w) (by omega : r+(3*p+2) ≤ 6*p) hc
  have hp := congrArg (fun x : ℕ => x*p) (show w+3 = 2*n by omega)
  dsimp only at hp
  have hn : n ≤ 4+3*h := by nlinarith only [He,hp,s.flux,hw,hs]
  have hn4 : n = 4 := by omega
  have hw5 : w = 5 := by omega
  have hh := hspec hw5
  have hf := s.flux
  rw [hw5] at hh
  rw [hn4] at hf
  omega

theorem two (s : Shell N M n p h) (hw : w+2 = N+1) (hr : r < p-2)
    (hc : w*(3*p-1-r)+2*r ≤ 2*M) : False := by
  have hs := s.size
  have hl := s.large
  have He := monotone_cost (by omega : 2 ≤ w) (by omega : r+(2*p+2) ≤ 3*p-1) hc
  have hp := congrArg (fun x : ℕ => x*p) (show w+2 = 2*n by omega)
  dsimp only at hp
  have hu : 3*p-1+1 = 3*p := by omega
  nlinarith only [He,hp,s.flux,hw,hs,hl,hu,Nat.zero_le h]

end FQHEResearch.JainA09Budget
