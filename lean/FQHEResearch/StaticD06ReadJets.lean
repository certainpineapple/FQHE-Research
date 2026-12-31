import FQHEResearch.StaticD06PolynomialJets

/-! Identification of the five nonzero monomials at the contact
with the four linear output rows. The double occupation comes with
opposite signs in two orthogonal channels. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05
noncomputable section

variable (e : Edge) (c : Spin) (F : Wave 4) (a : ℕ)

theorem row_00 :
    excited (guiding e c F) a 0 0 = outputRow e (a+2) c 0 F := by
  rw [excited_00,output_apply]
  simp [guiding,transform,component,arity,flag,show a+2+1-2 = a+1 by omega,
    show a+2+2-2 = a+2 by omega,show (a:ℂ)+2-1 = a+1 by ring]

theorem row_10 :
    excited (guiding e c F) a 1 0 = outputRow e (a+1) c 1 F := by
  rw [excited_10,output_apply]
  simp [guiding,transform,component,arity,flag,show a+1+2-2 = a+1 by omega]

theorem row_20 :
    excited (guiding e c F) a 2 0 = -outputRow e a c 2 F := by
  rw [excited_20,output_apply]
  simp [guiding,transform,component,arity,flag]

theorem row_02 :
    excited (guiding e c F) a 0 2 = outputRow e a c 2 F := by
  rw [excited_02,output_apply]
  simp [guiding,transform,component,arity,flag]

theorem row_01 :
    excited (guiding e c F) a 0 1 = outputRow e (a+1) c 3 F := by
  rw [excited_01,output_apply]
  simp [guiding,transform,component,arity,flag]

/-- The Fischer norm at the output, with the Gaussian center moment
h!/2^h and the squared dilation 4^a for r = 2ξ. Exchange by the
opposite sign is extended by zero, as prescribed before (D.14). -/
def jetTerm (p M : ℕ) (e : Edge) (c : Spin) (F : Wave 4) (b h a : ℕ) :=
  if (a+b)%2 = (p-1)%2 ∧ a+b < p then
    StaticD01.planeWeight p / 2 * (4^a * h.factorial / 2^h) *
    fockMass (outgoing M (a+2-(b+h)) c) (excited (guiding e c F) a b h)
  else 0

def planarContact (p M : ℕ) (e : Edge) (F : Wave 4) :=
  ∑ c : Spin, ∑ b ∈ Finset.range p, ∑ h ∈ Finset.range 3, ∑ a ∈ Finset.range p,
    jetTerm p M e c F b h a

theorem term_zero {p M b h a : ℕ} (hb : 2 < b ∨ 0 < b ∧ 0 < h) :
    jetTerm p M e c F b h a = 0 := by
  have hv : excited (guiding e c F) a b h = 0 := by
    rcases hb with hb|⟨hb,hh⟩
    · obtain ⟨k,rfl⟩ : ∃ k, b = k+3 := ⟨b-3,by omega⟩
      exact (excited_high _ _ _ _).1
    · obtain ⟨k,rfl⟩ : ∃ k, b = k+1 := ⟨b-1,by omega⟩
      obtain ⟨l,rfl⟩ : ∃ l, h = l+1 := ⟨h-1,by omega⟩
      exact excited_mixed _ _ _ _
  simp [jetTerm,hv,fockMass]

end
end FQHEResearch.StaticD06
