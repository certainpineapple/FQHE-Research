import FQHEResearch.ChargedB02PowerQPSphere

namespace FQHEResearch.SingleQP
open Polynomial PowerQP

/-!
B.26. We use the effective flux m = n−2 to avoid subtraction in the
slot counts. There is one trimer and m+1 pairs. The third shell has
m+5 labels, of which exactly one is occupied. The case m = 0 is included.
-/

abbrev slots (m : ℕ) := 2*m+1+3*1
abbrev Label (m : ℕ) := ChargedQPLabel (m+1+1) (m+5)
abbrev Index (m : ℕ) := chargedB02HighIndex (0+1) (m+5)
abbrev State (m : ℕ) := MvPolynomial (Fin (slots m+1)) ℂ

theorem counts (s n : ℕ) (hn : 2 ≤ n) :
    slots (n-2)+1 = 2*n+1 ∧ (n-2)+5=n+3 ∧
    s*slots (n-2)+(n-2)=(2*s+1)*n-2 := by
  have h : slots (n-2)=2*n := by unfold slots; omega
  rw [h]
  refine ⟨rfl,by omega,?_⟩
  rw [add_mul,one_mul,mul_comm 2 s,mul_assoc]
  omega

/-- The sequential trimer weight is at most 2s. There is at least
one ordinary pair, whose weight is strictly less than 2s. -/
theorem weight_ne (s m : ℕ) (hs : 1 ≤ s) :
    ((1:ℕ):ℂ)*(beta s:ℂ)+((m+1:ℕ):ℂ)*(gamma s:ℂ) ≠ ((s*slots m:ℕ):ℂ) := by
  have hb : beta s ≤ 2*(s:ℝ) := by
    match s with
    | 0 | 1 | 2 => norm_num [beta]
    | k+3 => simp [beta]
  have hg : gamma s < 2*(s:ℝ) := by
    unfold gamma
    linarith [Nat.cast_nonneg (α:=ℝ) s]
  have h : ((1:ℕ):ℝ)*beta s+((m+1:ℕ):ℝ)*gamma s < ((s*slots m:ℕ):ℝ) := by
    calc
      _ < 2*(s:ℝ)+((m+1:ℕ):ℝ)*(2*(s:ℝ)) := by
        rw [Nat.cast_one,one_mul]
        exact add_lt_add_of_le_of_lt hb (mul_lt_mul_of_pos_left hg (by positivity))
      _ = _ := by unfold slots; push_cast; ring
  intro he
  apply h.ne
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast] using he

noncomputable def project (s m : ℕ) (U V W : Label m → ℂ[X]) :
    (Index m → ℂ) →ₗ[ℂ] State m :=
  integralMap s m (chargedB02QPMixedTensors m 1 (m+5)) U V W

noncomputable def decoder (s m : ℕ) : State m →ₗ[ℂ] (Index m → ℂ) :=
  (chargedQPQuadraticDen (s*slots m+m))^(slots m+1) •
    mixedDecoder s m 1 (m+5) ((s*slots m:ℕ):ℂ)

/-- Exact finite inverse on the literal quadratic-spinor product
integral, uniform in the choice of the third-shell lifts. -/
theorem recover (s m : ℕ) (hs : 1 ≤ s)
    (U V W : Label m → ℂ[X]) (hUV : PhysicalRows (s*slots m) m U V W) :
    Function.LeftInverse (decoder s m) (project s m U V W) ∧
    Module.finrank ℂ (LinearMap.range (project s m U V W))=m+5 := by
  have he := physical_recover (r:=2*m+1) (h:=1) s
    (chargedB02QPMixedTensors m 1 (m+5))
    (mixedDecoder s m 1 (m+5) ((s*slots m:ℕ):ℂ))
    (fun A B f=>mixed_decoder_apply s hs m 1 (m+5) _ (weight_ne s m hs) A B f) U V W hUV
  exact ⟨he.1,he.2.trans (Nat.choose_one_right _)⟩

theorem nonzero (s m : ℕ) (hs : 1 ≤ s)
    (U V W : Label m → ℂ[X]) (hUV : PhysicalRows (s*slots m) m U V W)
    (f : Index m→ℂ) (hf : f ≠ 0) : project s m U V W f ≠ 0 := by
  intro he
  apply hf
  exact (recover s m hs U V W hUV).1.injective (he.trans (map_zero _).symm)

noncomputable def read (s m : ℕ) (z : Fin 1 → ℂ) : State m →ₗ[ℂ] ℂ :=
  (chargedB02Eval (Fin.elim0 : Fin 0→ℂ)).comp
    ((pairs s m (chargedB02Extra (m+5) (m+1))).comp (trimers s (2*m+1) 1 z))

theorem decoder_zero (s m : ℕ) (H : State m) (hz : ∀ z, read s m z H=0) :
    decoder s m H = 0 := by
  classical
  rw [decoder,LinearMap.smul_apply]
  suffices mixedDecoder s m 1 (m+5) ((s*slots m:ℕ):ℂ) H = 0 by rw [this,smul_zero]
  funext U
  simp only [mixedDecoder,chargedB02GridRecover,LinearMap.pi_apply,LinearMap.comp_apply]
  rw [Pi.zero_apply]
  refine Eq.trans ?_ (map_zero (chargedB02GridCoeff (chargedB02Nodes (m+5)) (chargedB02HighTuple U)))
  congr 1
  funext t
  rw [LinearMap.pi_apply]
  split
  · rw [LinearMap.smul_apply]
    apply smul_eq_zero_of_right
    exact hz _
  · exact LinearMap.zero_apply _

/-- Nonzero third-shell data are detected already by one prescribed
trimer and the fixed m+1 spectator pairs. -/
theorem detected (s m : ℕ) (hs : 1 ≤ s)
    (U V W : Label m → ℂ[X]) (hUV : PhysicalRows (s*slots m) m U V W)
    (f : Index m→ℂ) (hf : f ≠ 0) :
    ∃ z, read s m z (project s m U V W f) ≠ 0 := by
  by_contra! h
  exact hf (((recover s m hs U V W hUV).1 f).symm.trans (decoder_zero s m _ h))

theorem trimer_detected (s m : ℕ) (hs : 1 ≤ s)
    (U V W : Label m → ℂ[X]) (hUV : PhysicalRows (s*slots m) m U V W)
    (f : Index m→ℂ) (hf : f ≠ 0) :
    ∃ w, trimerRead s (2*m+1+1) w (project s m U V W f) ≠ 0 := by
  obtain ⟨z,hz⟩ := detected s m hs U V W hUV f hf
  refine ⟨z 0,fun he=>hz ?_⟩
  simp only [read,trimers,LinearMap.comp_apply,LinearMap.id_apply,he,map_zero]

end FQHEResearch.SingleQP
