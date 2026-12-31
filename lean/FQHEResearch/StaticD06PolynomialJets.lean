import FQHEResearch.StaticD06Observations

/-! Literal coefficient extraction for (D.2) in the outgoing Fock basis.
The variables of a series are r = z₂−z₁, ξ̄ and C†/√2, where C† is the
normalized center cyclotron creation operator. Thus the two particle
creators are C†/√2 ± (ξ̄−∂ᵣ). No harmonic degrees have been truncated. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05
noncomputable section

abbrev PolySeries := ℕ → ℕ → ℕ → P 4

def vacuum (v : ℕ → P 4) : PolySeries := fun a b h =>
  if b = 0 ∧ h = 0 then v a else 0

def rel (u : PolySeries) : PolySeries := fun a b h =>
  (if b = 0 then 0 else u a (b-1) h) - (a+1:ℂ) • u (a+1) b h

def com (u : PolySeries) : PolySeries := fun a b h =>
  if h = 0 then 0 else u a b (h-1)

def raiseA (u : PolySeries) : PolySeries := com u - rel u
def raiseB (u : PolySeries) : PolySeries := com u + rel u

abbrev Guiding := Spin → ℕ → P 4

def excited (v : Guiding) : PolySeries :=
  vacuum (v (false,false)) + raiseB (vacuum (v (false,true))) +
  raiseA (vacuum (v (true,false))) + raiseA (raiseB (vacuum (v (true,true))))

def guiding (e : Edge) (c : Spin) (F : Wave 4) : Guiding :=
  fun b a => extract e a (F (pattern e b c))

theorem excited_00 (v : Guiding) (a : ℕ) :
    excited v a 0 0 = v (false,false) a -
    (a+1:ℂ) • (v (false,true) (a+1) - v (true,false) (a+1)) -
    ((a+1:ℂ)*(a+2)) • v (true,true) (a+2) := by
  simp [excited,raiseA,raiseB,com,rel,vacuum,smul_sub,mul_smul,
    show ∀ z : ℂ, z+1+1 = z+2 from fun z => by ring]
  abel

theorem excited_10 (v : Guiding) (a : ℕ) :
    excited v a 1 0 = v (false,true) a - v (true,false) a +
      (2*((a:ℂ)+1)) • v (true,true) (a+1) := by
  simp [excited,raiseA,raiseB,com,rel,vacuum,mul_smul,two_smul]
  abel

theorem excited_20 (v : Guiding) (a : ℕ) : excited v a 2 0 = -v (true,true) a := by
  simp [excited,raiseA,raiseB,com,rel,vacuum]

theorem excited_01 (v : Guiding) (a : ℕ) :
    excited v a 0 1 = v (false,true) a + v (true,false) a := by
  simp [excited,raiseA,raiseB,com,rel,vacuum]

theorem excited_02 (v : Guiding) (a : ℕ) : excited v a 0 2 = v (true,true) a := by
  simp [excited,raiseA,raiseB,com,rel,vacuum]

theorem excited_mixed (v : Guiding) (a b h : ℕ) : excited v a (b+1) (h+1) = 0 := by
  simp [excited,raiseA,raiseB,com,rel,vacuum]

theorem excited_high (v : Guiding) (a b h : ℕ) :
    excited v a (b+3) h = 0 ∧ excited v a b (h+3) = 0 := by
  simp [excited,raiseA,raiseB,com,rel,vacuum]

end
end FQHEResearch.StaticD06
