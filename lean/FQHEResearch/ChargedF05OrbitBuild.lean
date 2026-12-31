import FQHEResearch.ChargedF05Mixed
import FQHEResearch.ChargedF05Ladder

/-! Realize any singleton monomial orbit with no further marker.
Taking a commutator amounts to subtracting two allowed placements
of a power sum, one on each side of the two-copy operation. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows
variable {n m k j p : ℕ}

def comm (p n : ℕ) (q : Chart k j) (d : Fin m → ℕ) (F G : Symbol k) : V (n+1) :=
  diag (n+1) (mix (gen q (n+1)) (sequence (system p n q) (List.finRange (n+1))) d
    (chargedPowerResidueInput p (realize q (n+1) F))) * realize q (n+1) G

theorem comm_build (p n : ℕ) (d : Fin m → ℕ) (F G : Symbol k) :
    ∃ t : Program k, ∀ q : Chart k j, run p (n+1) t q = comm p n q d F G := by
  induction m generalizing F G with
  | zero =>
    refine ⟨.row F G,fun q => ?_⟩
    rw [run,atom,raw_formula,comm,mix,seq_rows]
    rfl
  | succ m ih =>
    let R : Symbol k := X (.inr (d 0+1))
    obtain ⟨s,hs⟩ := ih (d ∘ Fin.succ) (R*F) G
    obtain ⟨t,ht⟩ := ih (d ∘ Fin.succ) F (R*G)
    refine ⟨.add s (.scale (-1) t),fun q => ?_⟩
    have e : diag (n+1) (gen q (n+1) (d 0)) = realize q (n+1) R :=
      diag_rename (n+1) 0 _
    rw [run,run,hs,ht,comm,comm,comm,map_mul,map_mul,input_mul,mix,map_sub,map_mul,e]
    unfold gen R
    rw [map_neg,map_one]
    ring

theorem comm_orbit (p n : ℕ) (q : Chart k j) (d : Fin (n+1) → ℕ) :
    comm p n q d 1 1 =
      C (∏ i, multiplier p (d i)) * (base p (n+1) * (wall (n+1) q * orbit d)) := by
  have h := mix_top (system p n q) id d (chargedPowerResidueInput p 1)
  simp only [List.map_id_fun,id_eq] at h
  rw [comm,map_one,mul_one]
  change diag (n+1) (mix (system p n q).P _ _ _) = _
  rw [h,map_mul,principal,diag_input]
  ring

theorem multiplier_ne (hp : 2 ≤ p) (r : ℕ) : multiplier p r ≠ 0 := by
  have h₀ : c p ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    exact sub_ne_zero.mpr (by exact_mod_cast (show p ≠ 1 by omega))
  exact mul_ne_zero (neg_ne_zero.mpr h₀)
    (by exact_mod_cast (Nat.succ_ne_zero r))

theorem orbit_build (hp : 2 ≤ p) (d : Fin n → ℕ) :
    Built p (fun q : Chart k j => wall n q * orbit d) := by
  cases n with
  | zero =>
    refine ⟨.row 1 1,fun q => ?_⟩
    simp [run,atom,raw,wall,orbit,base,chargedVandermonde_nested]
  | succ n =>
    obtain ⟨t,ht⟩ := comm_build (j:=j) (k:=k) p n d 1 1
    let z := ∏ i, multiplier p (d i)
    have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => multiplier_ne hp _
    exact ⟨.scale z⁻¹ t,fun q => by
      rw [run,ht,comm_orbit,← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul]⟩

end FQHEResearch.OrbitalWindow.Mark
