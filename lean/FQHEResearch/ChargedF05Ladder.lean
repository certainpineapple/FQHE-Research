import FQHEResearch.ChargedF05Normal
import FQHEResearch.ChargedF05Divide

/-! W.H. Eliminate one marker table at a time, from the largest
number of marked singletons down to zero. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {k j n p : ℕ}

def Built (p : ℕ) (T : Chart k j → V n) :=
  ∃ t : Program k, ∀ q, run p n t q = base p n * T q

def FreeBuild (p k : ℕ) :=
  ∀ {n j : ℕ} (T : Chart k j → V n), Family (coeffs k j) T →
    (∀ q, Sym (T q)) → Built p (fun q => wall n q * T q)

theorem step (hp : 1 ≤ p) (hk : 1 ≤ k) (hu : k ≤ 2) (hb : FreeBuild p k)
    (hn : ∀ q : Chart k j, Normal p (n+1) q)
    (T : Chart k j → V (n+1)) (S : Chart k (j+1) → V n)
    (hr : Family (coeffs k j) T) (hs : ∀ q, Sym (T q))
    (he : ∀ q i, pin n (q.w i) (T q) = C (marker p q i) * S (push q i))
    (h : Built p S) : Built p T := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨G,hG,sG,zG,eG⟩ := correction hp hk hu hn t hr hs
    (fun q i => by rw [ht,he,mul_left_comm])
  obtain ⟨F,hF,sF,eF⟩ := free_factor G hG sG zG
  obtain ⟨s,hS⟩ := hb F hF sF
  exact ⟨.add t s,fun q => by rw [run,hS,eG,eF]⟩

theorem ladder (hp : 1 ≤ p) (hk : 1 ≤ k) (hu : k ≤ 2) (hb : FreeBuild p k)
    (T : ∀ m r : ℕ, Chart k r → V m)
    (hr : ∀ m r, Family (coeffs k r) (T m r))
    (hs : ∀ m r q, Sym (T m r q))
    (he : ∀ m r q i, pin m (q.w i) (T (m+1) r q) =
      C (marker p q i) * T m (r+1) (push q i))
    (hn : ∀ q : Chart k j, Normal p n q) : Built p (T n j) := by
  induction n generalizing j with
  | zero =>
    have h (q : Chart k j) : wall 0 q = 1 := by simp [wall]
    simpa only [h,one_mul] using hb (T 0 j) (hr 0 j) (hs 0 j)
  | succ n ih =>
    exact step hp hk hu hb hn _ _ (hr _ _) (hs _ _) (he n j)
      (ih (Normal.next hp hn))

end FQHEResearch.OrbitalWindow.Mark
