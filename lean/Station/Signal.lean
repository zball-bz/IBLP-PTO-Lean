import Station.Compile

/-! The last image point in a row is implicit. It may be the actual
endpoint of the current path or the new endpoint of a retained prefix.
Only the strictly earlier image points are used here. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext
open YNext.Band (Face)
variable {m s i j t u v w k l n x y : ℕ} {f g F G : Fn} {B : Book}
  {X : Diagram} {r q : Line}

def beginAt (m u i v : ℕ) := if u=v then wall m i else 0

structure Signal (m : ℕ) (B : Book) (s u i v : ℕ) (f G : Fn) (r : Line) : Prop where
  big : 1 < r.period
  min : r.minPt = (B u).atN (beginAt m u i v)
  cut : r.pivot = (B u).atN (cell m i s)
  next : r.center = (B u).atN (cell m i (s+1))
  pairs : ∀ x, beginAt m u i v ≤ x → x<cell m i s →
    Cell r ((B u).atN x) ((B u).atN (x+1)) (G (span m f x))

theorem wallOffset (l : s ≤ m+1) (b : x < 1+s) :
    x < width m := by unfold width;omega

theorem Direct.signal (d : Direct m B s u i v j f) :
    Signal m B s u i v f (B v).atN ((B v).row (cell m j s)) := by
  rcases d.wire.levels.eq_or_lt with rfl|a
  · have h := d.flat
    have eq : ∀ i x, wall m i+(1+x)=cell m i x := fun _ _ => (Nat.add_assoc ..).symm
    refine ⟨h.large,by rw [beginAt,if_pos rfl];exact h.left,
      h.pivot.trans (congrArg _ (eq ..)),by rw [h.center,Nat.add_assoc,eq],?_⟩
    intro x p b
    rw [beginAt,if_pos rfl] at p
    obtain ⟨y,rfl⟩ : ∃ y, x=wall m i+y := ⟨x-wall m i,by omega⟩
    have l : y<1+s := by unfold cell at b;omega
    rw [span_at _ _ _ (wallOffset d.wire.grade l),d.wire.last,Nat.add_assoc]
    exact h.cell _ l
  have q := d.up a
  exact ⟨q.large,by rw [beginAt,if_neg a.ne];exact q.left,q.pivot,q.center,fun _ _ l => q.cell _ l⟩

namespace Signal
variable (p : Signal m B s u i v f G r)
include p

theorem horizontal (e : u=v) (l : s≤m+1) (a : f i=j) :
    Face r (fun t => (B u).atN (wall m i+t)) (fun t => G (wall m j+t)) (1+s) := by
  have h : ∀ i x, wall m i+(1+x)=cell m i x := fun _ _ => (Nat.add_assoc ..).symm
  refine ⟨p.big,by rw [p.min,beginAt,if_pos e,Nat.add_zero],
    by rw [p.cut,h],by rw [p.next,Nat.add_assoc,h],?_⟩
  intro t b
  have d := p.pairs (wall m i+t) (by rw [beginAt,if_pos e];omega) (by unfold cell;omega)
  rwa [span_at _ _ _ (wallOffset l b),a,Nat.add_assoc] at d

theorem vertical (e : u<v) :
    Face r (B u).atN (G ∘ span m f) (cell m i s) :=
  ⟨p.big,by rw [p.min,beginAt,if_neg e.ne],p.cut,p.next,
    fun x l => p.pairs x (by rw [beginAt,if_neg e.ne];omega) l⟩

theorem change (e : Agree i f g) (l : s≤m+1) : Signal m B s u i v g G r :=
  ⟨p.big,p.min,p.cut,p.next,fun x a b => by
    rw [← e.span x (b.le.trans (cell_mono le_rfl l))]
    exact p.pairs x a b⟩

theorem send (d : OK X r) (a : beginAt m u i v ≤ x) (b : x<cell m i s) :
    move X r ((B u).atN x) = G (span m f x) := d.active_point (p.pairs x a b)

theorem send_wall (d : OK X r) (a : s≤m+1) (b : x<1+s) :
    move X r ((B u).atN (wall m i+x)) = G (wall m (f i)+x) := by
  rw [p.send d (by unfold beginAt;split <;> omega) (by unfold cell;omega),
    span_at _ _ _ (wallOffset a b)]

theorem input (d : OK X r) :
    0<(B u).atN (cell m i s) := by
  have q := p.pairs (wall m i) (by unfold beginAt;split <;> omega) (wall_lt ..)
  have b := q.lt d.form
  have t : (B u).atN (wall m i) < r.pivot := q.below d.form
  rw [p.cut] at t
  omega

end Signal

theorem rewind_plain (e : Rewind X r q) (d : Qedge X (move X r (line X r.pivot).pivot)
    (move X r (line X r.pivot).center)) : q = takeRow X r := by
  rw [e.first,noGap _,nativeEmpty]
  rw [e.mapped.center e.src.sh,e.mapped.pivot e.src.sh,d.father]

theorem rewind_next (e : Rewind X r q) (d : Qedge X (move X r (line X r.pivot).pivot)
    (move X r (line X r.pivot).center)) :
    q.center=move X r (line X r.pivot).center ∧ q.period=(line X r.pivot).period := by
  rw [rewind_plain e d]
  exact ⟨e.mapped.center e.src.sh,e.mapped.per⟩

end GapStudy.Station
