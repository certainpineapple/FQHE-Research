import FQHEResearch.LaughlinE05States

namespace FQHEResearch.LaughlinE05
open MvPolynomial Equiv Finset
open FQHEResearch.LaughlinE04 (P Expo Fits box erased delta readout readout_zero)
noncomputable section

variable {a L m r : ℕ}

def pair (L : ℕ) (u : P a) : P a →ₗ[ℝ] ℝ :=
  (lcoeff ℝ (box a L)).comp (LinearMap.mul ℝ _ u)

theorem pair_apply (p q : P a) : pair L p q = coeff (box a L) (p*q) := rfl

theorem pair_rename (p : P a) (σ : Perm (Fin a)) :
    coeff (box a L) (rename σ p) = coeff (box a L) p := by
  have h : (box a L).mapDomain σ = box a L := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    rfl
  simpa only [h] using coeff_rename_mapDomain σ σ.injective p (box a L)

theorem pair_alt {p : P a} (hp : Alternates p) (σ : Perm (Fin a)) (q : P a) :
    pair L p (rename σ q) = sgn σ * pair L p q := by
  have h : sgn σ • rename σ p = p := by
    rw [hp,smul_smul,show ((Perm.sign σ : ℤ) : ℝ) = sgn σ from rfl,sgn_sq,one_smul]
  rw [pair_apply,pair_apply]
  have ht : p * rename σ q = sgn σ • rename σ (p*q) := by
    rw [map_mul,← smul_mul_assoc,h]
  rw [ht,coeff_smul,pair_rename,smul_eq_mul]

def wave (L : ℕ) (hm : m+1=2*r) : Sym a →ₗ[ℝ] State a L where
  toFun p := ⟨pair L (delta a ^ m * p.val), pair_alt (delta_alternates hm p),
    fun q hq => (Ideal.mul_mem_left (erased a L) _ hq) _ (fun _ => le_rfl)⟩
  map_add' := by
    intro p q
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    change pair _ _ _ = pair _ _ _ + pair _ _ _
    simp [pair_apply,mul_add,add_mul]
  map_smul' := by
    intro c p
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    change pair _ _ _ = c • pair _ _ _
    simp [pair_apply,mul_smul_comm,smul_mul_assoc]

theorem wave_apply (hm : m+1=2*r) (p : Sym a) (q : P a) :
    (wave L hm p).val q = coeff (box a L) ((delta a ^ m * p.val) * q) := rfl

def orbitalTest (L : ℕ) (e : Expo a) : P a := monomial (box a L - e) 1

theorem pair_orbital (p : P a) {e : Expo a} (he : Fits L e) :
    pair L p (orbitalTest L e) = coeff e p := by
  have h : e + (box a L - e) = box a L := add_tsub_cancel_of_le he
  rw [pair_apply,orbitalTest]
  conv_lhs => arg 1; rw [← h]
  rw [coeff_mul_monomial,mul_one]

theorem wave_coeff (hm : m+1=2*r) (p : Sym a) {e : Expo a} (he : Fits L e) :
    (wave L hm p).val (orbitalTest L e) = coeff e (delta a ^ m * p.val) :=
  pair_orbital _ he

theorem wave_zero (hm : m+1=2*r) (p : Sym a) :
    wave L hm p = 0 ↔ readout a m L p.val = 0 := by
  constructor
  · intro hz
    apply readout_zero.mpr
    intro e he
    rw [← wave_coeff hm p he,hz]
    rfl
  · intro h
    have hp : delta a ^ m * p.val ∈ erased a L := readout_zero.mp h
    apply Subtype.ext
    apply LinearMap.ext
    intro q
    exact (Ideal.mul_mem_right q _ hp) _ (fun _ => le_rfl)

end
end FQHEResearch.LaughlinE05
