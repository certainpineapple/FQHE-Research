import FQHEResearch.StaticD02AllRows

/-! Unconditional identification with the B.3 row space at Jastrow degree p*q. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

def rowOutput (p m q : ℕ) (D : Label m → chargedPowerLiteralE p m q)
    (T : Exterior m (q+1)) : Poly (q+1) :=
  chargedQPProjectOnList (fun r => (D r).val.1) (fun r => (D r).val.2) (fun _ => 0)
    T.val (List.finRange (q+1)) ((chargedVandermonde : Poly (q+1))^p)

/-- All alternating combinations of the first-order rows allowed in B.3. -/
def cfSpace (p m q : ℕ) : Set (Poly (q+1)) :=
  {f | ∃ D T, rowOutput p m q D T = f}

theorem from_rows (p m q : ℕ) (D : Label m → chargedPowerLiteralE p m q)
    (T : Exterior m (q+1)) :
    ∃ U, scaled p m q (projected p m q U) = rowOutput p m q D T := by
  choose f g hfg hD using fun r => chargedB01SpinorRow_surjective m ((p*q:ℕ):ℂ)
    (D r) (chargedPowerPhysicalDen_nonzero p m q)
  refine ⟨transform (rowMatrix f g) (q+1) T, ?_⟩
  rw [arbitrary_projection p f g hfg]
  have ha := funext fun r => congrArg Prod.fst (hD r)
  have hb := funext fun r => congrArg Prod.snd (hD r)
  dsimp only at ha hb
  rw [ha,hb]
  rfl

theorem to_rows (p m q : ℕ) (T : Exterior m (q+1)) :
    scaled p m q (projected p m q T) ∈ cfSpace p m q := by
  let D : Label m → chargedPowerLiteralE p m q := fun r =>
    ⟨_, chargedB01SpinorRow_mem m ((p*q:ℕ):ℂ) _ _ (canonical_bounds r)⟩
  refine ⟨D,T,?_⟩
  have h := arbitrary_projection p chargedBasisF chargedBasisG canonical_bounds T
  rw [canonical_transform] at h
  exact h.symm

theorem cf_kernel (p m q : ℕ) (hp : 1 ≤ p) :
    scaled p m q '' (ker (S p (q+1) (p*q+m)) : Set _) = cfSpace p m q := by
  rw [projected_kernel p m q hp]
  ext f
  constructor
  · rintro ⟨_,⟨T,rfl⟩,rfl⟩
    exact to_rows p m q T
  · rintro ⟨D,T,rfl⟩
    obtain ⟨U,hU⟩ := from_rows p m q D T
    exact ⟨_,⟨U,rfl⟩,hU⟩

theorem mem_kernel_iff (hp : 1 ≤ p) (x : lowest p (q+1) (p*q+m)) :
    x ∈ ker (S p (q+1) (p*q+m)) ↔ scaled p m q x ∈ cfSpace p m q := by
  rw [← cf_kernel p m q hp]
  exact ((scaled_injective p m q).mem_set_image).symm

end
end FQHEResearch.StaticD02
