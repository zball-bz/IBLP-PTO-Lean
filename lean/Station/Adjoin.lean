import Station.Action

/-! Closing a segment at a prescribed point, then beginning the next
segment at exactly that point. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext
variable {m i j n x y l u v r z : ℕ} {B E : Book} {X Y : Diagram} {A : Page} {f : Fn}

def page (X : Diagram) (f : Fn) (n : ℕ) : Page := ⟨n,f,fun i => line X (f i)⟩
def add (B : Book) (v n : ℕ) (A : Page) : Book :=
  fun u => if u=v+1 then A else B.limit v n u

@[simp] theorem add_end (B : Book) (v n : ℕ) (A : Page) : add B v n A (v+1)=A := if_pos rfl
@[simp] theorem add_prev (B : Book) (v n : ℕ) (A : Page) :
    add B v n A v=(B v).trim n := by simp [add]
theorem add_old (B : Book) (l : u<v) (n : ℕ) (A : Page) :
    add B v n A u=B u := by rw [add,if_neg (by omega),Book.low _ _ l]

theorem front_add (B : Book) (v n : ℕ) (A : Page) : Front B (add B v n A) v n :=
  ⟨fun _ l => (add_old _ l _ _).symm,fun _ l => by rw [add_prev,Page.at_trim _ l],
    fun _ l => by rw [add_prev,Page.row_trim _ l]⟩

theorem Trail.extend (h : Trail m B X v n) (p : (E v).stop=n)
    (a : Front B E v n) (z : (E v).trim n=E v)
    (s : Segment m E X (v+1) r) (e : (B v).atN n=(E (v+1)).atN 0) :
    Trail m E X (v+1) r := by
  have j := h.move a h.long le_rfl (.refl h.end_room) h.std
  refine ⟨h.std,?_,?_,?_⟩
  · intro u l
    rcases l.eq_or_lt with rfl|t
    · rw [endAt,if_pos rfl];exact s
    rw [endAt,if_neg t.ne]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with rfl|l
    · rw [p];exact j.final
    exact j.before l
  · intro u l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|t
    · rw [p,←a.addr _ le_rfl,e]
    exact j.join _ t
  intro u l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|t
  · rwa [p]
  exact j.closed _ t

theorem Trail.adjoin (h : Trail m B X v n) {A : Page}
    (s : Segment m (add B v n A) X (v+1) r) (e : (B v).atN n=A.atN 0) :
    Trail m (add B v n A) X (v+1) r := by
  refine h.extend ?_ (front_add ..) ?_ s ?_
  · rw [add_prev];rfl
  · rw [add_prev,Page.trim_trim _ le_rfl]
  rwa [add_end]

structure Rise (m : ℕ) (B : Book) (v i : ℕ) : Prop where
  positive : 0 < i
  old : peak m i < (B v).stop
  faces : ∀ x, 0<x → x≤top m i →
    YNext.Band.Face ((B (v+1)).row x) (B v).atN (B (v+1)).atN x
  sizes : ∀ x, 0<x → x≤top m i → ((B (v+1)).row x).count=x+1

namespace Rise
variable (p : Rise m B v i)
include p

omit p in
theorem level {s} (e : cell m j s ≤ top m i) : j ≤ i := by
  by_contra! b
  exact (slot_lt b (Nat.le_succ m)).not_ge ((wall_lt _ _ s).le.trans e)

theorem edge {s} (a : s≤m+1) (e : cell m j s ≤ top m i) :
    Direct m B s v j (v+1) j id := by
  induction j using Nat.strong_induction_on generalizing s with
  | h j ih =>
    have l := level e
    have t : Live m B s v j := by
      refine ⟨(cell_mono l le_rfl).trans_lt p.old,?_⟩
      intro z
      subst s
      rw [wall_peak]
      exact (Nat.succ_le_succ e).trans_lt p.old
    refine ⟨⟨a,⟨rfl,fun _ _ l _ => l⟩,Nat.le_succ _,fun v => (Nat.ne_of_lt (Nat.lt_succ_self _) v).elim,
        fun _ => ⟨rfl,t⟩⟩,?_,?_⟩
    · rw [Visible,if_neg (Nat.ne_of_lt (Nat.lt_succ_self _)),vertical]
      have b := p.faces _ (Nat.lt_trans (by decide) (cell_pos ..)) e
      exact b.congr (fun _ _ => rfl) fun y _ => congrArg _ (span_id _ _)
    intro _ k d q h
    exact (ih k d h (((slot_lt d h).trans (wall_lt ..)).le.trans e)).edge

theorem all (l : j ≤ i) : Through m B m v j (v+1) j id :=
  fun _ e => (p.edge (e.trans (Nat.le_succ _)) (cell_mono l e)).edge

theorem panel : Panel m B (v+1) (top m i) := by
  have h := (top_mono (m:=m) p.positive)
  have b : 2 ≤ top m i := by rw [top_one] at h;omega
  refine ⟨h,fun t => (Nat.succ_ne_zero _ t).elim,?_,?_,?_⟩
  · intro _
    exact ⟨(p.sizes 1 (by decide) (by omega)).le,v,Nat.lt_succ_self _,
      by rw [p.sizes _ (by decide) b];decide,(p.faces 2 (by decide) b).pivot⟩
  · intro j s l r _
    exact ⟨_,_,_,p.edge (l.trans (Nat.le_succ _)) r⟩
  intro j r
  refine .inr ⟨_,_,_,p.edge le_rfl r,p.all (level r),?_⟩
  intro e
  have t := wall_pos m (j+1)
  exact ⟨by rw [p.sizes _ (by omega) e];omega,(p.faces _ (by omega) e).pivot⟩

#print axioms panel
end Rise
end GapStudy.Station
