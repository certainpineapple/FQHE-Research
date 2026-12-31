import FQHEResearch.StaticD06Cross

/-! Normalized matching polynomials and their coefficient map. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05.Four MvPolynomial
open scoped InnerProductSpace
noncomputable section

def root (M : ℕ) (s : Slot) := Real.sqrt (rawWeight M s)

def basis (M : ℕ) (s : Slot) := C ((root M s : ℂ)⁻¹) * raw M s

def analyze (p M : ℕ) (f : P 4) : Band :=
  fun s => if s ∈ slots p then pairing M (basis M s) f else 0

def synth (p M : ℕ) (x : Band) : P 4 := ∑ s ∈ slots p, C (x s) * basis M s

def fockMass (M : ℕ) (f : P 4) := ‖tensor M f‖^2 / M.factorial

theorem root_pos (M : ℕ) (s : Slot) : 0 < root M s :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (ketWeight_pos _ _ _))

theorem root_square (M : ℕ) (s : Slot) : (root M s : ℂ)^2 = rawWeight M s := by
  rw [← Complex.ofReal_pow,root,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

theorem pairing_self (M : ℕ) (f : P 4) : pairing M f f = (fockMass M f : ℂ) := by
  rw [pairing,inner_self_eq_norm_sq_to_K,fockMass]
  simp

variable {p M : ℕ} {s r : Slot}

theorem basis_relative (hm : cutoff p ≤ M) (hs : s ∈ slots p) :
    StaticD05.Relative 4 M (basis M s) :=
  (raw_relative hm hs).scale _

theorem synth_relative (hm : cutoff p ≤ M) (x : Band) :
    StaticD05.Relative 4 M (synth p M x) := by
  have h (a : Finset Slot) (ha : a ⊆ slots p) :
      StaticD05.Relative 4 M (∑ s ∈ a, C (x s) * basis M s) := by
    induction a using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero _
    | @insert i a hi ih =>
      rw [Finset.sum_insert hi]
      exact ((basis_relative hm (ha (Finset.mem_insert_self _ _))).scale _).add
        (ih (Finset.Subset.trans (Finset.subset_insert _ _) ha))
  exact h _ (Finset.Subset.refl _)

theorem basis_gram (hm : 2 * cutoff p < M) (hs : s ∈ slots p) (hr : r ∈ slots p) :
    pairing M (basis M s) (basis M r) = if s = r then 1 else 0 := by
  rw [basis,basis,pairing_left,pairing_mul,raw_gram hm hs hr]
  split
  · subst r
    have hn := Complex.ofReal_ne_zero.mpr (root_pos M s).ne'
    rw [← root_square,star_inv₀,Complex.star_def,Complex.conj_ofReal]
    field_simp
    ring
  · simp

theorem pairing_synth (hm : 2 * cutoff p < M) (x : Band) (hs : s ∈ slots p) :
    pairing M (basis M s) (synth p M x) = x s := by
  rw [synth,pairing_sum,Finset.sum_eq_single_of_mem s hs]
  · rw [pairing_mul,basis_gram hm hs hs,if_pos rfl,mul_one]
  · intro r hr hne
    rw [pairing_mul,basis_gram hm hs hr,if_neg hne.symm,mul_zero]

theorem analyze_synth {ε : ℕ} (hm : 2 * cutoff p < M) {x : Band} (hx : Statistics p ε x) :
    analyze p M (synth p M x) = x := by
  funext s
  rw [analyze]
  split_ifs with hs
  · exact pairing_synth hm x hs
  · symm
    by_contra hn
    exact hs (mem_slots.mpr (hx.support s.1 s.2.1 s.2.2 hn).1)

end
end FQHEResearch.StaticD06
