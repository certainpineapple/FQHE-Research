import FQHEResearch.ChargedB03Kernel
import FQHEResearch.ChargedB03Sum
import FQHEResearch.ChargedB05Parent
import FQHEResearch.ChargedB05Peak
import FQHEResearch.ChargedB03Labels

/-! Physical inclusion of the three generated branches.
Here the subspaces use the same spherical norm as originalH. -/

namespace FQHEResearch.SingleHole
open JainA02PhysicalHilbert JainA02FluxBasis
open Exciton hiding Peak

variable {q m p J : ℕ} {x : H q (p*q+m)}
  {g : ℕ → ℝ} {g6 : ℝ}

theorem ordinary_branch (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (hx : x ∈ sector p m q) :
    branch J x ≤ sector p m q :=
  branch_le (physical_stable _ (ordinary_axis hp hm)).2.1 hx

theorem admitted_branch (hx : x ∈ admitted p m q) :
    branch J x ≤ admitted p m q :=
  branch_le (physical_stable _ (U_axis p m q)).2.1 hx

theorem admitted_le (hp : 1 ≤ p) (hq : 6 < q+1)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) :
    admitted p m q ≤ kernel q (p*q+m) p g g6 := by
  intro v hv
  obtain ⟨f,rfl⟩ := (physicalEquiv _ _).surjective v
  rw [admitted,Submodule.mem_comap,polynomial_eq] at hv
  obtain ⟨hs,h0⟩ := U_original hp hq f hv g g6 hg hg6
  rw [kernel,JainA05Eigenspace.sector_mem,zero_smul]
  exact ⟨h0,hs⟩

theorem orthogonal_split {M : ℕ} {U V W : Submodule ℂ (H q M)}
    (hu : U ≤ W) (hv : V ≤ Wᗮ) (hw : W ≤ U ⊔ V) : W = U ∧ V = (U ⊔ V) ⊓ Wᗮ := by
  have he : W = U := by
    refine le_antisymm ?_ hu
    intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp (hw ha)
    have hm : c ∈ W := by simpa using W.sub_mem ha (hu hb)
    have hz : c = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp (hv hc) _ hm)
    rwa [hz,add_zero]
  refine ⟨he,le_antisymm (le_inf le_sup_right hv) ?_⟩
  intro a ha
  obtain ⟨h,h'⟩ := Submodule.mem_inf.mp ha
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp h
  have hm : b ∈ Wᗮ := by simpa using (Wᗮ).sub_mem h' (hv hc)
  have hz : b = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hm _ (hu hb))
  rwa [hz,zero_add]

end FQHEResearch.SingleHole

/-! Saturation of the 3n bound. The first two multiplets together
exhaust the B01 image, and its orthogonal complement within the
kernel consists of just the third multiplet. -/

namespace FQHEResearch.SingleHole
open JainA02PhysicalHilbert JainA09Invariant
open Exciton hiding Peak

variable {n p : ℕ} {g : ℕ → ℝ} {g6 : ℝ}

abbrev State (n p : ℕ) := H (2*n) (sphere n p)

noncomputable abbrev space (n p : ℕ) (g : ℕ → ℝ) (g6 : ℝ) :=
  kernel (2*n) (sphere n p) p g g6

structure Decomposition (n p : ℕ) (g : ℕ → ℝ) (g6 : ℝ) (x y z : State n p) : Prop where
  upper : Peak (n+1) x
  lower : Peak (n-1) y
  dressed : Peak (n-3) z
  full : space n p g g6 = branch (n+1) x ⊔ branch (n-1) y ⊔ branch (n-3) z
  two : sector p (n-1) (2*n) = branch (n+1) x ⊔ branch (n-1) y
  extra : branch (n-3) z = space n p g g6 ⊓ (sector p (n-1) (2*n))ᗮ
  exact_space : space n p g g6 = admitted p (n-1) (2*n)
  dimension : Module.finrank ℂ (space n p g g6) = 3*n

theorem decompose (hn : 4 ≤ n) (hp : 1 ≤ p)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
    {x y z : State n p} (hx : Peak (n+1) x) (hy : Peak (n-1) y) (hz : Peak (n-3) z)
    (hx' : x ∈ sector p (n-1) (2*n)) (hy' : y ∈ sector p (n-1) (2*n))
    (hz' : z ∈ admitted p (n-1) (2*n)) (ho : z ∈ (sector p (n-1) (2*n))ᗮ) :
    Decomposition n p g g6 x y z := by
  let W := sector p (n-1) (2*n)
  let V := admitted p (n-1) (2*n)
  let A : Submodule ℂ (State n p) := branch (n+1) x ⊔ branch (n-1) y
  let B := branch (n-3) z
  have hm : n-1+4 ≤ 2*n+1 := by omega
  have ha : A ≤ W := sup_le (ordinary_branch hp hm hx') (ordinary_branch hp hm hy')
  have hb : B ≤ Wᗮ := branch_le (sector_orthogonal hp hm).2.1 ho
  have hw : W ≤ V := sector_in_admitted hp hm
  have hu : A ⊔ B ≤ V := sup_le (ha.trans hw) (admitted_branch hz')
  have hv : V ≤ space n p g g6 := admitted_le hp (by omega) hg hg6
  have hd : Module.finrank ℂ (A ⊔ B : Submodule ℂ (State n p)) = 3*n := by
    unfold A B
    rw [hx.triple hy hz (by omega) (by omega) (by omega)]
    omega
  have hk : space n p g g6 = A ⊔ B := by
    symm
    apply Submodule.eq_of_le_of_finrank_le (hu.trans hv)
    rw [hd]
    exact kernel_le hg hg6 hn hp (le_of_eq (sphere_eq (by omega) p))
  have h := orthogonal_split ha hb ((hw.trans hv).trans hk.le)
  exact ⟨hx,hy,hz,hk,h.1,by rw [hk]; exact h.2,
    le_antisymm (hk.le.trans hu) hv,by rw [hk,hd]⟩

end FQHEResearch.SingleHole
