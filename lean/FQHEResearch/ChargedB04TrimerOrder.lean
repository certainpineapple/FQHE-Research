import FQHEResearch.ChargedB04Ladder
import FQHEResearch.ChargedB02QPPhysicalTrimerPenaltyIdeal

namespace FQHEResearch.SingleQP
open MvPolynomial PowerQP

open JainA02RelativeIdeal

private theorem head_pow_pair (q r : ℕ) (w : ℂ) (H : Poly (q+2)) :
    chargedPowerDiff 0 r (chargedPairSpecialize (q+1) w H) =
      chargedPairSpecialize (q+1) w (chargedPowerDiff 2 r H) := by
  induction r generalizing H with
  | zero => rfl
  | succ r ih =>
    have h : chargedPartial 0 (chargedPairSpecialize (q+1) w H) =
        chargedPairSpecialize (q+1) w (chargedPartial 2 H) :=
      (chargedPairSpecialize_partial_tail w 0 H).symm
    rw [chargedPowerDiff,chargedPowerDiff,h,ih]

private theorem third_pow (q r : ℕ) (w : ℂ) (H : Poly (q+2)) :
    chargedTripleSpecialize q w (chargedPowerDiff 2 r H) =
      chargedTripleJet q w 0 0 r H := by
  induction r generalizing H with
  | zero => rfl
  | succ r ih => rw [chargedPowerDiff,ih,chargedTripleJet_partial2]

private theorem second_pow (q k r : ℕ) (w : ℂ) (H : Poly (q+2)) :
    chargedTripleJet q w 0 0 r (chargedPowerDiff 1 k H) =
      chargedTripleJet q w 0 k r H := by
  induction k generalizing H with
  | zero => rfl
  | succ k ih => rw [chargedPowerDiff,ih,chargedTripleJet_partial1]

/-- The two-stage extraction is a genuine mixed partial of order
k + 2(k+3) = 3p−3 at the triple diagonal, not a directional limit. -/
theorem sequential_jet (q k : ℕ) (w : ℂ) (H : Poly (q+2)) :
    sequential k q w H = chargedTripleJet q w 0 k (2*(k+3)) H := by
  change chargedResidueHeadSpecialize q w (chargedPowerDiff 0 (2*(k+3))
    (chargedPairSpecialize (q+1) w (chargedPowerDiff 1 k H))) = _
  rw [head_pow_pair]
  change chargedTripleSpecialize q w _ = _
  rw [third_pow,second_pow]

theorem trimer_jet (s q : ℕ) (hs : 1≤s) (w : ℂ) :
    ∃ a b c : ℕ, a+b+c=3*s-3 ∧ ∃ u : ℂ, u≠0 ∧
      ∀ H : Poly (q+2), trimerRead s q w H = C u*chargedTripleJet q w a b c H := by
  match s with
  | 0 => omega
  | 1 =>
    refine ⟨0,0,0,rfl,1,one_ne_zero,?_⟩
    intro H
    rw [map_one,one_mul]
    rfl
  | 2 =>
    refine ⟨0,1,2,rfl,1/2,by norm_num,?_⟩
    exact chargedTripleExtract_eq_jet q w
  | k+3 =>
    refine ⟨0,k,2*(k+3),by omega,1,one_ne_zero,?_⟩
    intro H
    rw [map_one,one_mul]
    exact sequential_jet q k w H

theorem jet_relative (q t : ℕ) (w : ℂ) (a b c : ℕ) (ha : a+b+c<t)
    (P : Poly (q+2)) (hP : P∈relativeIdeal (0 : Fin (q+3)) (chargedQPHeadTriple q) t) :
    chargedTripleJet q w a b c P=0 := by
  have hz : chargedTripleJet q w a b c 0=0 := by
    have h := chargedTripleJet_Cmul q w a b c 0 (0 : Poly (q+2))
    simpa using h
  have hstrong : ∀ H : Poly (q+2), chargedTripleJet q w a b c (P*H)=0 := by
    unfold relativeIdeal at hP
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨r,rfl⟩ := hP
      intro H
      exact chargedQPTripleJet_relativeGenerator_zero q t w r a b c H ha
    | zero => intro H; simp only [zero_mul,hz]
    | add P Q _ _ hI hJ =>
      intro H
      rw [add_mul,chargedTripleJet_add,hI H,hJ H,add_zero]
    | smul r P _ hI =>
      intro H
      change chargedTripleJet q w a b c ((r*P)*H)=0
      rw [mul_comm r P,mul_assoc]
      exact hI (r*H)
  simpa only [mul_one] using hstrong 1

theorem forbidden_jet (s m : ℕ) (hs : 1≤s)
    (U V W : Label m → Polynomial ℂ) (hUV : PhysicalRows (s*slots m) m U V W)
    (f : Index m→ℂ) (hf : f≠0) :
    ∃ w : ℂ, ∃ a b c : ℕ, a+b+c=3*s-3 ∧
      chargedTripleJet (2*m+1+1) w a b c (project s m U V W f) ≠ 0 := by
  obtain ⟨w,hw⟩ := trimer_detected s m hs U V W hUV f hf
  obtain ⟨a,b,c,h,u,_,hu⟩ := trimer_jet s (2*m+1+1) hs w
  refine ⟨w,a,b,c,h,?_⟩
  intro he
  exact hw (by rw [hu,he,mul_zero])

theorem outside_ideal (s m : ℕ) (hs : 1≤s)
    (U V W : Label m → Polynomial ℂ) (hUV : PhysicalRows (s*slots m) m U V W)
    (f : Index m→ℂ) (hf : f≠0) :
    project s m U V W f ∉ relativeIdeal 0 (chargedQPHeadTriple (2*m+1+1)) (3*s-1) := by
  obtain ⟨w,a,b,c,h,hne⟩ := forbidden_jet s m hs U V W hUV f hf
  intro hm
  exact hne (jet_relative _ _ _ _ _ _ (by omega) _ hm)

end FQHEResearch.SingleQP
