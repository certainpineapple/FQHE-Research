import FQHEResearch.ChargedB09MinorUncompressed
import FQHEResearch.ChargedB09TripleReindex

/-! Label the exact uncompressed recursion by the chosen two Jastrow
powers and row index. No numerical search, no arbitrary mask reader. -/
namespace FQHEResearch.ChargedB09

structure TripleLabel where
  x : ℕ
  y : ℕ
  row : ℕ
  value : ℤ

def TripleLabel.encode (u : TripleLabel) : Term :=
  ((1 <<< u.x) + (1 <<< (8+u.y)) + (1 <<< (16+u.row)),u.value)

def labelledEntries (k e r : ℕ) : List TripleLabel :=
  let l := level k r
  let i := orbit r
  let t := e+l-i
  if e+l < i || t > 14 then [] else
  let c := coeff l i t
  if c == 0 then [] else
  (List.range 8).filterMap fun x =>
    if x ≤ t && t-x < 8 then some ⟨x,t-x,r,c⟩ else none

def labelledColumn (k e : ℕ) (high : Bool) : List TripleLabel :=
  let rows := if high then List.range' 10 (4+2*k) else List.range 10
  rows.flatMap (labelledEntries k e)

private theorem map_filterMap_exact {α β γ : Type*} (f : β → γ)
    (g : α → Option β) (l : List α) :
    (l.filterMap g).map f = l.filterMap (fun x => (g x).map f) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : g x <;> simp [List.filterMap_cons,h,ih]

private theorem map_flatMap_exact {α β γ : Type*} (f : β → γ)
    (g : α → List β) (l : List α) :
    (l.flatMap g).map f = l.flatMap (fun x => (g x).map f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,ih]

theorem labelledEntries_exact (k e r : ℕ) :
    (labelledEntries k e r).map TripleLabel.encode = entries k e r := by
  unfold labelledEntries entries
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rw [map_filterMap_exact]
      apply congrArg (fun g => (List.range 8).filterMap g)
      funext x
      split
      · rename_i hx
        have hle : x ≤ e+level k r-orbit r := by
          have hxy : x ≤ e+level k r-orbit r ∧ e+level k r-orbit r-x < 8 := by
            simpa only [Bool.and_eq_true,decide_eq_true_eq] using hx
          exact hxy.1
        change some ((1 <<< x) + (1 <<< (8+(e+level k r-orbit r-x))) + (1 <<< (16+r)),
          coeff (level k r) (orbit r) (e+level k r-orbit r)) = _
        rw [show 8+(e+level k r-orbit r-x) = 8+(e+level k r-orbit r)-x by omega]
      · rfl

theorem labelledColumn_exact (k e : ℕ) (high : Bool) :
    (labelledColumn k e high).map TripleLabel.encode = column k e high := by
  unfold labelledColumn column
  dsimp only
  rw [map_flatMap_exact]
  simp only [labelledEntries_exact]

/-- All label data are fixed by the original column guard. In particular
there is at most one label for each pair consisting of the first copy
power and the input row. -/
theorem labelledEntries_spec {k e r : ℕ} {u : TripleLabel}
    (hu : u ∈ labelledEntries k e r) :
    u.row = r ∧ u.x < 8 ∧ u.y < 8 ∧
      u.x + u.y + orbit r = e + level k r ∧
      u.value = coeff (level k r) (orbit r) (u.x+u.y) ∧ u.value ≠ 0 := by
  unfold labelledEntries at hu
  dsimp only at hu
  split at hu
  · contradiction
  · rename_i ht
    split at hu
    · contradiction
    · rename_i hc
      obtain ⟨x,hx,hxu⟩ := List.mem_filterMap.mp hu
      split at hxu
      · rename_i hxy
        have hs : (⟨x,e+level k r-orbit r-x,r,coeff (level k r) (orbit r)
          (e+level k r-orbit r)⟩ : TripleLabel) = u := Option.some.inj hxu
        subst u
        have hg : ¬ (e + level k r < orbit r) ∧ ¬ (e+level k r-orbit r > 14) := by
          simpa only [Bool.or_eq_true,decide_eq_true_eq,not_or] using ht
        have hxy' : x ≤ e+level k r-orbit r ∧ e+level k r-orbit r-x < 8 := by
          simpa only [Bool.and_eq_true,decide_eq_true_eq] using hxy
        have hsum : x+(e+level k r-orbit r-x) = e+level k r-orbit r := by omega
        have hn : coeff (level k r) (orbit r) (e+level k r-orbit r) ≠ 0 := by
          simpa only [beq_iff_eq] using hc
        refine ⟨rfl,List.mem_range.mp hx,hxy'.2,?_,?_,hn⟩
        · change x+(e+level k r-orbit r-x)+orbit r=e+level k r
          rw [hsum]
          omega
        · change coeff (level k r) (orbit r) (e+level k r-orbit r) =
            coeff (level k r) (orbit r) (x+(e+level k r-orbit r-x))
          rw [hsum]
      · contradiction

theorem labelledColumn_spec {k e : ℕ} {high : Bool} {u : TripleLabel}
    (hu : u ∈ labelledColumn k e high) :
    (if high then 10 ≤ u.row ∧ u.row < 14+2*k else u.row < 10) ∧
      u.x < 8 ∧ u.y < 8 ∧ u.x+u.y+orbit u.row = e+level k u.row ∧
      u.value = coeff (level k u.row) (orbit u.row) (u.x+u.y) ∧ u.value ≠ 0 := by
  obtain ⟨r,hr,hu'⟩ := List.mem_flatMap.mp hu
  obtain ⟨rfl,hx,hy,he,hc,hn⟩ := labelledEntries_spec hu'
  refine ⟨?_,hx,hy,he,hc,hn⟩
  cases high
  · exact List.mem_range.mp hr
  · obtain ⟨j,hj,he⟩ := List.mem_range'.mp hr
    change 10 ≤ u.row ∧ u.row < 14+2*k
    omega

theorem label_key_unique {k e : ℕ} {high : Bool} {u v : TripleLabel}
    (hu : u ∈ labelledColumn k e high) (hv : v ∈ labelledColumn k e high)
    (hx : u.x = v.x) (hr : u.row = v.row) : u = v := by
  obtain ⟨_,_,_,he,hc,_⟩ := labelledColumn_spec hu
  obtain ⟨_,_,_,hf,hd,_⟩ := labelledColumn_spec hv
  rcases u with ⟨ux,uy,ur,uc⟩
  rcases v with ⟨vx,vy,vr,vc⟩
  dsimp only at *
  subst vx
  subst vr
  have hy : uy = vy := by omega
  subst vy
  have hval : uc = vc := hc.trans hd.symm
  rw [hval]

structure LabelledPath where
  labels : List TripleLabel
  term : Term

def appendLabel (p : LabelledPath) (u : TripleLabel) : LabelledPath :=
  ⟨p.labels ++ [u], productTerm p.term u.encode⟩

def pathWedge (a : List LabelledPath) (b : List TripleLabel) : List LabelledPath :=
  a.flatMap fun p => b.filterMap fun u =>
    if p.term.1 &&& u.encode.1 == 0 then some (appendLabel p u) else none

theorem pathWedge_exact (a : List LabelledPath) (b : List TripleLabel) :
    (pathWedge a b).map LabelledPath.term =
      wedge (a.map LabelledPath.term) (b.map TripleLabel.encode) := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    simp only [pathWedge,List.flatMap_cons,List.map_append,List.map_cons,wedge] at *
    rw [map_filterMap_exact]
    congr 1
    rw [List.filterMap_map]
    apply congrArg (fun g => b.filterMap g)
    funext u
    change Option.map LabelledPath.term
      (if p.term.1 &&& u.encode.1 == 0 then some (appendLabel p u) else none) =
      (if p.term.1 &&& u.encode.1 == 0 then some (productTerm p.term u.encode) else none)
    split <;> rfl

def labelledMinor (k : ℕ) : List ℕ → ℕ → List LabelledPath
  | [], h => if h == 0 then [⟨[],(0,1)⟩] else []
  | e :: es, h =>
    pathWedge (labelledMinor k es h) (labelledColumn k e false) ++
      if h == 0 then [] else pathWedge (labelledMinor k es (h-1)) (labelledColumn k e true)

theorem labelledMinor_exact (k : ℕ) (es : List ℕ) (h : ℕ) :
    (labelledMinor k es h).map LabelledPath.term = rawMinor k es h := by
  induction es generalizing h with
  | nil =>
    by_cases hh : h == 0 <;> simp [labelledMinor,rawMinor,hh]
  | cons e es ih =>
    rw [labelledMinor,rawMinor,List.map_append,pathWedge_exact,ih,labelledColumn_exact]
    congr 1
    by_cases hh : h == 0
    · simp [hh]
    · simp only [if_neg hh,pathWedge_exact,ih,labelledColumn_exact]

theorem minor_labelled_pairing {K : Type*} [CommRing K]
    (k : ℕ) (es : List ℕ) (h : ℕ) (x : ℕ → K) :
    pairing x (minor k es h) =
      pairing x ((labelledMinor k es h).map LabelledPath.term) := by
  rw [labelledMinor_exact,minor_uncompressed]

theorem pathWedge_mem {a : List LabelledPath} {b : List TripleLabel}
    {p : LabelledPath} :
    p ∈ pathWedge a b ↔ ∃ q ∈ a, ∃ u ∈ b,
      q.term.1 &&& u.encode.1 = 0 ∧ appendLabel q u = p := by
  unfold pathWedge
  constructor
  · intro h
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,he⟩ := List.mem_filterMap.mp h
    by_cases hd : q.term.1 &&& u.encode.1 == 0
    · exact ⟨q,hq,u,hu,eq_of_beq hd,by simpa [hd] using he⟩
    · simp [hd] at he
  · rintro ⟨q,hq,u,hu,hd,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨q,hq,List.mem_filterMap.mpr ⟨u,hu,?_⟩⟩
    simp [hd]

def foldEncoded (l : List TripleLabel) : Term :=
  l.foldl (fun t u => productTerm t u.encode) (0,1)

theorem labelledMinor_term {k : ℕ} {es : List ℕ} {h : ℕ} {p : LabelledPath}
    (hp : p ∈ labelledMinor k es h) : p.term = foldEncoded p.labels := by
  induction es generalizing h p with
  | nil =>
    by_cases hh : h == 0
    · have he : p = ⟨[],(0,1)⟩ := by simpa [labelledMinor,hh] using hp
      subst p
      rfl
    · simp [labelledMinor,hh] at hp
  | cons e es ih =>
    rw [labelledMinor,List.mem_append] at hp
    rcases hp with hp|hp
    · obtain ⟨q,hq,u,hu,hd,rfl⟩ := pathWedge_mem.mp hp
      simp only [appendLabel,foldEncoded,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [ih hq] <;> rfl
    · by_cases hh : h == 0
      · simp [hh] at hp
      · rw [if_neg hh] at hp
        obtain ⟨q,hq,u,hu,hd,rfl⟩ := pathWedge_mem.mp hp
        simp only [appendLabel,foldEncoded,List.foldl_append,List.foldl_cons,List.foldl_nil]
        rw [ih hq] <;> rfl

/-- A retained labelled path has no extra choice of coefficient or
accumulated mask once its individual labels are fixed. -/
theorem labelledMinor_path_unique {k : ℕ} {es : List ℕ} {h : ℕ}
    {p q : LabelledPath} (hp : p ∈ labelledMinor k es h)
    (hq : q ∈ labelledMinor k es h) (he : p.labels = q.labels) : p = q := by
  have ht : p.term = q.term := by rw [labelledMinor_term hp,labelledMinor_term hq,he]
  cases p; cases q
  simp_all

theorem compatible_full_low16 (a : ℕ) (u : Term) :
    u.1 % 65536 == 65535 - a % 65536 ↔
      a % 65536 + u.1 % 65536 = 65535 := by
  rw [beq_iff_eq]
  have ha := Nat.mod_lt a (by decide : 0 < 65536)
  omega

end FQHEResearch.ChargedB09
