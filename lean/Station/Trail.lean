import Station.Operations
import YNext.Fibre
import YNext.Seek
import TR.Boundary

/-! Actual segmented parent paths. Only a completed segment needs a
normalized final page. The live segment may extend past the working
point and is read only up to the specified bound. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext
variable {m s t i j x y u v n l : ℕ} {X Y : Diagram} {B E : Book} {f : Fn}

structure Direct (m : ℕ) (B : Book) (s u i v j : ℕ) (f : Fn) : Prop where
  wire : Wire m B s u i v j f
  seen : Visible m B s u i v j f
  prev : u<v → ∀ k, k < i → Through m B (m+1) u k v (f k) f

theorem Direct.edge (a : Direct m B s u i v j f) : Edge m B s u i v j f :=
  .row a.wire a.seen a.prev

theorem Direct.flat (p : Direct m B s u i u j f) : horizontal m B s u i j := by
  have h := p.seen
  rwa [Visible,if_pos rfl] at h

theorem Direct.up (p : Direct m B s u i v j f) (t : u<v) : vertical m B s u i v j f := by
  have h := p.seen
  rwa [Visible,if_neg t.ne] at h

theorem Direct.across (p : i<j) (a : s≤m) (q : horizontal m B s u i j) :
    Direct m B s u i u j (jump i j) :=
  ⟨Wire.across _ _ a p,by rw [Visible,if_pos rfl];exact q,fun t => (Nat.lt_irrefl _ t).elim⟩

theorem Direct.move (d : Direct m B s u i v j f) (l : Front B E v (cell m j s)) :
    Direct m E s u i v j f := by
  have a := d.wire
  refine ⟨a.swap l,?_,fun e k b => (d.prev e k b).move (l.earlier (a.lower b) le_rfl)⟩
  rw [Visible]
  rcases a.levels.eq_or_lt with rfl|h
  · rw [if_pos rfl]
    exact (d.flat).move (a.progress rfl) (a.horiz rfl).2.1 l
  rw [if_neg h.ne]
  exact (d.up h).move h a l

structure Home (m : ℕ) (A : Page) : Prop where
  initial : ∀ i, i ≤ 4 → A.atN i=i
  small : A.row 3=quad 0 1 2 3
  long : A.row 4=three 2 3 4
  second : 2≤m → A.row 5=quad 2 3 4 5
  more : 3≤m → A.row (top m 0)=TR.start (A.atN (cell m 0 (m-1))) (A.atN (top m 0))

structure Later (B : Book) (u : ℕ) : Prop where
  header : ((B u).row 1).count ≤ 2
  base : ∃ v, v<u ∧ 1<((B u).row 2).count ∧ ((B u).row 2).pivot=(B v).atN 2

def Normal (m : ℕ) (B : Book) (u i s : ℕ) :=
  ∃ v j f, Direct m B s v j u i f

/-- In the vertical case we also require the same map at the
ordinary cells of this very station. Strictly earlier restrictions
alone do not cover the old station when inserting just after it. -/
def Last (m : ℕ) (B : Book) (u i n : ℕ) :=
  (((B u).row (peak m i)).count ≤ 2 ∧
     (wall m (i+1) ≤ n → ((B u).row (wall m (i+1))).count ≤ 2)) ∨
  ∃ v j f, Direct m B (m+1) v j u i f ∧ Through m B m v j u i f ∧
    (wall m (i+1) ≤ n → 2 < ((B u).row (wall m (i+1))).count ∧
      ((B u).row (wall m (i+1))).pivot = (B v).atN (wall m (j+1)))

structure Panel (m : ℕ) (B : Book) (u n : ℕ) : Prop where
  long : top m 1≤n
  home : u=0 → Home m (B u)
  later : 0<u → Later B u
  ordinary : ∀ i s, s≤m → cell m i s ≤ n → (0<u ∨ 0 < i) → Normal m B u i s
  last : ∀ i, peak m i ≤ n → Last m B u i n

structure Physical (X : Diagram) (A : Page) (n : ℕ) : Prop where
  track : Track X A.atN n
  limit : A.atN n ≤ X.length
  row : ∀ i, 0 < i → i≤n → A.row i = line X (A.atN i)

structure Segment (m : ℕ) (B : Book) (X : Diagram) (u n : ℕ) : Prop where
  profile : Panel m B u n
  path : Physical X (B u) n

def endAt (B : Book) (u n v : ℕ) := if v=u then n else (B v).stop

structure Trail (m : ℕ) (B : Book) (X : Diagram) (u n : ℕ) : Prop where
  std : Path D X
  all : ∀ v, v≤u → Segment m B X v (endAt B u n v)
  join : ∀ v, v<u → (B v).atN (B v).stop = (B (v+1)).atN 0
  closed : ∀ v, v<u → (B v).trim (B v).stop=B v

namespace Trail
variable (h : Trail m B X u n)
include h

theorem final : Segment m B X u n := by simpa only [endAt,if_true] using h.all u le_rfl
theorem before (l : v<u) : Segment m B X v (B v).stop := by
  simpa only [endAt,if_neg l.ne] using h.all v l.le

theorem track : Track X (B u).atN n := h.final.path.track
theorem long : top m 1≤n := h.final.profile.long

theorem drop (p : v≤u) : Trail m B X v (endAt B u n v) := by
  refine ⟨h.std,?_,fun _ e => h.join _ (e.trans_le p),fun _ e => h.closed _ (e.trans_le p)⟩
  intro s b
  have g := h.all s (b.trans p)
  rcases b.eq_or_lt with rfl|t
  · rw [endAt,if_pos rfl]
    exact g
  rw [endAt,if_neg t.ne]
  exact h.before (t.trans_le p)

end Trail
end GapStudy.Station
