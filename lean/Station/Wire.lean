import Station.Lift

/-! Ordinary edges at one cell. Horizontal edges are identity on
earlier stations. Vertical edges preserve the auxiliary station.
Only a vertical edge can be used at the last position. -/
namespace GapStudy.Station
open IBLP
open YNext.Band (Face)
variable {m i j k n s t u v w x y z : ℕ} {f g h : Fn} {B E : Book}

def jump (i j : ℕ) := push i (j-i)
theorem jump_at (l : i≤j) : jump i j i=j := by rw [jump,push_at];omega
theorem jump_old (j : ℕ) (l : x < i) : jump i j x=x := push_lt l

def Live (m : ℕ) (B : Book) (s u i : ℕ) : Prop :=
  peak m i < (B u).stop ∧ (s=m+1 → wall m (i+1) < (B u).stop)

theorem Live.earlier (h : Live m B s u i) (l : j < i) (t : ℕ) : Live m B t u j := by
  have a : wall m (j+1)<(B u).stop :=
    (wall_mono (show j+1 ≤ i from l)).trans_lt ((wall_lt ..).trans h.1)
  exact ⟨by rw [wall_peak] at a;omega,fun _ => a⟩

theorem Live.center (h : Live m B s u i) (e : s ≤ m+1) :
    cell m i (s+1) < (B u).stop := by
  by_cases p : s=m+1
  · have q := h.2 p
    rw [wall_peak] at q
    exact p.symm ▸ q
  exact (cell_mono le_rfl (by omega : s+1≤m+1)).trans_lt h.1

structure Wire (m : ℕ) (B : Book) (s u i v j : ℕ) (f : Fn) : Prop where
  grade : s ≤ m+1
  inc : Increasing i j f
  levels : u ≤ v
  horiz : u=v → i<j ∧ s ≤ m ∧ ∀ x, x < i → f x=x
  vert : u<v → f 0=0 ∧ Live m B s u i

namespace Wire
variable (p : Wire m B s u i v j f)

theorem across (B : Book) (u : ℕ) (a : s≤m) (e : i<j) : Wire m B s u i u j (jump i j) :=
  ⟨a.trans (Nat.le_succ _),⟨jump_at e.le,fun _ _ l _ => push_strict _ _ l⟩,le_rfl,
    fun _ => ⟨e,a,fun _ l => jump_old j l⟩,fun h => (Nat.lt_irrefl _ h).elim⟩

include p
theorem last : f i=j := p.inc.last
theorem lower (e : x < i) : f x<j := p.inc.early e
theorem small (e : u=v) (l : x < i) : f x=x := (p.horiz e).2.2 _ l
theorem jump_eq (e : u=v) : Agree i f (jump i j) := by
  intro x a
  rcases a.eq_or_lt with rfl|l
  · exact p.last.trans (jump_at (p.horiz e).1.le).symm
  exact (p.small e l).trans (jump_old j l).symm

theorem terminal (e : s=m+1) : u<v := by
  exact lt_of_le_of_ne p.levels fun q => Nat.not_succ_le_self _ (e ▸ (p.horiz q).2.1)

theorem limit (l : u<v) : peak m i<(B u).stop := (p.vert l).2.1
theorem earlier (l : u<v) : f 0=0 := (p.vert l).1

theorem first (b : 0 < i) : f 0=0 := by
  rcases p.levels.eq_or_lt with e|e
  · exact p.small e b
  exact p.earlier e

theorem no_aux (l : u<v) (a : i=0) : j=0 := p.last.symm.trans ((congrArg f a).trans (p.earlier l))

theorem positive (l : 0 < i) : 0<j := (p.first l).symm.trans_lt (p.lower l)
theorem progress (l : u=v) : i<j := (p.horiz l).1

theorem agree (q : Agree i f g) : Wire m B s u i v j g :=
  ⟨p.grade,p.inc.of_agree q,p.levels,
    fun e => ⟨(p.horiz e).1,(p.horiz e).2.1,
      fun _ l => (q _ l.le).symm.trans (p.small e l)⟩,
    fun e => ⟨(q _ (Nat.zero_le _)).symm.trans (p.earlier e),(p.vert e).2⟩⟩

theorem restrict (l : u<v) (a : x < i) (h : t ≤ m+1) :
    Wire m B t u x v (f x) f :=
  ⟨h,⟨rfl,fun _ _ r t => p.inc.lt r (t.trans a.le)⟩,l.le,fun e => (l.ne e).elim,
    fun _ => ⟨p.earlier l,(p.vert l).2.earlier a t⟩⟩

theorem comp (q : Wire m B s v j w k g) (ok : u=w ∨ 0 < i ∨ k=0) :
    Wire m B s u i w k (g ∘ f) := by
  have d := q.levels
  have b := p.levels
  refine ⟨p.grade,p.inc.trans q.inc,b.trans d,?_,?_⟩
  · intro e
    have a : u=v := by omega
    have t : v=w := by omega
    exact ⟨(p.progress a).trans (q.progress t),(p.horiz a).2.1,fun x h =>
      (q.small t (p.lower h)).trans (p.small a h)⟩
  intro e
  constructor
  · rcases ok with z|z|rfl
    · exact (e.ne z).elim
    · rw [Function.comp_apply,p.first z,q.first (p.positive z)]
    have h := p.inc.trans q.inc
    exact Nat.eq_zero_of_le_zero (h.room (Nat.zero_le _))
  rcases b.eq_or_lt with rfl|l
  · exact (q.vert e).2.earlier (p.progress rfl) _
  exact (p.vert l).2

end Wire

def horizontal (m : ℕ) (B : Book) (s u i j : ℕ) :=
  Face ((B u).row (cell m j s)) (fun x => (B u).atN (wall m i+x))
    (fun x => (B u).atN (wall m j+x)) (1+s)

def vertical (m : ℕ) (B : Book) (s u i v j : ℕ) (f : Fn) :=
  Face ((B v).row (cell m j s)) (B u).atN ((B v).atN ∘ span m f) (cell m i s)

def Visible (m : ℕ) (B : Book) (s u i v j : ℕ) (f : Fn) :=
  if u=v then horizontal m B s u i j else vertical m B s u i v j f

end GapStudy.Station
