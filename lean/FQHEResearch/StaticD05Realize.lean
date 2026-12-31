import FQHEResearch.StaticD05Window

/-! A right inverse for all incident cut projections on the high
cyclotron component. Its values are sums of high-occupancy packets. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane
noncomputable section

variable {M B : ℕ} {e : Fin 6}

def Synthesized (M B : ℕ) (e : Fin 6) (G : Wave 4) : Prop :=
  ∃ H : Incident e → Wave 4, (∀ i, H i ∈ Lifts M 0) ∧
    (∀ i, window M B i.val (H i) = H i) ∧ ∑ i, H i = G

theorem realize (hs : loss M B < 1) (F : Incident e → Wave 4)
    (hF : ∀ i, F i ∈ Lifts M 0) :
    ∃ G ∈ Lifts M 0, Synthesized M B e G ∧
      ∀ i : Incident e, window M B i.val G = window M B i.val (F i) := by
  let T : Incident e → Fin 7 := Subtype.val
  have ht : Function.Injective T := Subtype.val_injective
  have step (s : Pattern 4) : ∃ v : packet T (M + bars s) (B + bars s),
      (s = (fun _ => false) → ∀ i, v.val i = 0) ∧
      ∀ i, slice (T i) (M + bars s) (B + bars s) (∑ j, v.val j) =
        window M B (T i) (F i) s := by
    by_cases h : s = (fun _ => false)
    · refine ⟨0,fun _ _ => rfl, fun i => ?_⟩
      simp [window_apply,h,(hF i).1]
    let y : packet T (M + bars s) (B + bars s) :=
      ⟨fun i => window M B (T i) (F i) s,fun i =>
        ⟨(window_lifts _ B (hF i)).2 s,congrFun (window_twice (T i) B (hF i)) s⟩⟩
    have hc := (estimate_loss (M := M) (B := B) (d := M + bars s)
      (D := B + bars s) e (by omega) (Nat.add_le_add_left (bars_bound s) _)).trans_lt hs
    obtain ⟨v,hv⟩ := gram_surjective ht hc y
    exact ⟨v,fun h' => (h h').elim,fun i => congrFun (congrArg Subtype.val hv) i⟩
  choose v hv hz using step
  let H : Incident e → Wave 4 := fun i s => (v s).val i
  have hH (i) : H i ∈ Lifts M 0 := ⟨hv _ rfl i,fun s => ((v s).prop i).1⟩
  refine ⟨∑ i, H i, ⟨?_,?_⟩, ⟨H,hH,fun i => funext fun s => ((v s).prop i).2,rfl⟩, ?_⟩
  · rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ => (hH i).1
  · intro s
    rw [Finset.sum_apply]
    exact rel_sum fun i => (hH i).2 s
  · intro i
    funext s
    rw [window_apply,Finset.sum_apply]
    exact hz s i

end
end FQHEResearch.StaticD05.Four
