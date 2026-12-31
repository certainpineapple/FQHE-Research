import FQHEResearch.ChargedF05Root

/-! A polynomial in the free power sums can be expanded using the
full B block or the full particle set. The difference in power sums
is a polynomial in the centers and is absorbed by the E block. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
variable {k n m : ℕ}

abbrev Center (k : ℕ) := MvPolynomial (Fin k) ℂ

def restrict (f : Chart k 0 → V m →+* V n) :=
  (∀ q z, f q (C z) = C z) ∧
  ∀ a, ∃ H : Center k, ∀ q, f q (powers m a) = C (eval q.w H) + powers n a

theorem expand (f : Chart k 0 → V m →+* V n) (hf : restrict f)
    (R : (Chart k 0 → V n) → Prop)
    (ha : ∀ F G, R F → R G → R (fun q => F q + G q))
    (hs : ∀ F G, R F → R G → R (fun q => F q - G q))
    (hb : ∀ (H : Center k) G, Sym G → R (fun q => C (eval q.w H) * f q G))
    (T : Symbol k) : R (fun q => realize q n T) := by
  have h (P : Symbol k) (H : Center k) (G : V m) (hg : Sym G) :
      R (fun q => C (eval q.w H) * f q G * realize q n P) := by
    induction P using MvPolynomial.induction_on generalizing H G with
    | C z =>
      convert hb (H*C z) G hg using 1
      funext q
      simp only [realize,aeval_C,map_mul,eval_C,algebraMap_eq]
      ring
    | add F G h g =>
      simp only [map_add,mul_add]
      exact ha _ _ (h _ _ hg) (g _ _ hg)
    | mul_X F i h =>
      cases i with
      | inl i =>
        convert h (H*X i) G hg using 1
        funext q
        simp only [map_mul,realize,aeval_X,Sum.elim_inl,eval_X]
        ring
      | inr a =>
        obtain ⟨B,hB⟩ := hf.2 a
        have hg' : Sym (G*powers m a) := fun σ => by rw [map_mul,hg σ,powers_sym m a σ]
        convert hs _ _ (h H _ hg') (h (H*B) G hg) using 1
        funext q
        simp only [map_mul,realize,aeval_X,Sum.elim_inr,marked_zero,map_zero,zero_add,hB]
        ring
  have hg : Sym (1:V m) := fun _ => map_one _
  simpa only [map_one,one_mul] using h T 1 1 hg

def pinOne (q : Chart 1 0) : V (n+1) →+* V n := pin n (q.w 0)
def pinTwo (q : Chart 2 0) : V (n+2) →+* V n := (pin n (q.w 1)).comp (pin (n+1) (q.w 0))
def specOne (q : Chart 1 0) : V (n+2) →+* V n := chargedPairSpecialize n (q.w 0)
def specTwo (q : Chart 2 0) : V (n+4) →+* V n :=
  (chargedPairSpecialize n (q.w 1)).comp (chargedPairSpecialize (n+2) (q.w 0))

theorem pinOne_restrict : restrict (pinOne (n:=n)) :=
  ⟨fun _ _ => chargedResidueHeadSpecialize_C .., fun a => ⟨X 0^a,fun q => by
    rw [pinOne,pin_powers]; simp⟩⟩

theorem pinTwo_restrict : restrict (pinTwo (n:=n)) := by
  constructor
  · intro q z; simp [pinTwo,pin,chargedResidueHeadSpecialize_C]
  · intro a
    refine ⟨X 0^a + X 1^a,fun q => ?_⟩
    rw [pinTwo,RingHom.comp_apply,pin_powers,map_add,pin_powers]
    simp [pin,chargedResidueHeadSpecialize_C,add_assoc]

theorem specOne_restrict : restrict (specOne (n:=n)) :=
  ⟨fun _ _ => chargedPairSpecialize_C .., fun a => ⟨X 0^a+X 0^a,fun q => by
    rw [specOne,spec_powers]; simp [add_assoc]⟩⟩

theorem specTwo_restrict : restrict (specTwo (n:=n)) := by
  constructor
  · intro q z; simp [specTwo,chargedPairSpecialize_C]
  · intro a
    refine ⟨X 0^a+X 0^a+X 1^a+X 1^a,fun q => ?_⟩
    rw [specTwo,RingHom.comp_apply,spec_powers,map_add,map_add,spec_powers]
    simp [chargedPairSpecialize_C,add_assoc]

end FQHEResearch.OrbitalWindow.Mark
