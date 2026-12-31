import FQHEResearch.ChargedB09Calibration
import FQHEResearch.ChargedB09States
import FQHEResearch.ChargedB09L1
import FQHEResearch.ChargedB09L2
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! In a fixed spin sector, form the projected span first. Only then
impose all the contact equations. -/

namespace FQHEResearch.ChargedB09

structure Screen where
  spin : ℕ
  n : ℕ
  d : ℕ
  tests : List Obs
  points : List Probe

def spinOne : Screen := ⟨1,8,2,L1.T,L1.P⟩
def spinTwo : Screen := ⟨2,27,5,L2.T,L2.P⟩

def shell (k : ℕ) : Probe → Row := if k == 0 then ordinary else single k

noncomputable section

namespace Screen

variable (S : Screen)

abbrev Target := (Fin S.n → ℂ) × (Fin S.d → ℂ)

def readings (k : ℕ) (x : ℕ → ℂ) : S.Target :=
  (evaluate S.n (matrix (shell k) S.tests) x,
    evaluate S.d (S.points.map (shell k)) x)

def pool (limit : ℕ) : Submodule ℂ S.Target :=
  Submodule.span ℂ {y | ∃ k x, (k = 0 ∨ 2 ≤ k ∧ k ≤ limit) ∧ Highest k x ∧
    (if k = 0 then Supported 2 0 S.spin x else Supported k 1 S.spin x) ∧
    y = S.readings k x}

def survivors (limit : ℕ) :=
  (S.pool limit).comap (LinearMap.inr ℂ (Fin S.n → ℂ) (Fin S.d → ℂ))

theorem admitted {k limit : ℕ} (hk : 2 ≤ k) (hd : k ≤ limit)
    {x : ℕ → ℂ} (hh : Highest k x) (hs : Supported k 1 S.spin x) :
    S.readings k x ∈ S.pool limit := by
  apply Submodule.subset_span
  exact ⟨k,x,Or.inr ⟨hk,hd⟩,hh,by rw [if_neg (by omega)]; exact hs,rfl⟩

theorem mem {limit : ℕ} {u : S.Target} (hu : u ∈ S.pool limit)
    (hz : u.1 = 0) : u.2 ∈ S.survivors limit := by
  change (0,u.2) ∈ S.pool limit
  rw [← hz]
  exact hu

theorem mono {a b : ℕ} (h : a ≤ b) : S.survivors a ≤ S.survivors b := by
  apply Submodule.comap_mono
  apply Submodule.span_mono
  rintro _ ⟨k,x,hk,hh,hs,rfl⟩
  exact ⟨k,x,by omega,hh,hs,rfl⟩

end Screen
end

end FQHEResearch.ChargedB09
