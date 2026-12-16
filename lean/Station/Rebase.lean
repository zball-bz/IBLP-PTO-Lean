import Station.Trail
import YNext.Blue

namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext
variable {m s t i j x y u v n l k : ℕ} {X Y Z : Diagram} {B E : Book} {A : Page}

theorem wall_one (m : ℕ) : wall m 1=m+5 := by
  rw [show 1=0+1 from rfl,wall_next,wall_zero,width]
  omega

theorem top_one (m : ℕ) : top m 1=m+m+6 := by
  rw [top,cell,wall_one]
  omega

theorem top_zero (m : ℕ) : top m 0=m+3 := by
  rw [top,cell,wall_zero]
  omega

theorem Home.move (d : Home m (B u)) (p : Front B E u n) (a : top m 1 ≤ n) :
    Home m (E u) := by
  have l := top_mono (m:=m) (Nat.zero_le 1)
  rw [top_one] at a l
  refine ⟨fun _ t => (p.addr _ (by omega)).symm.trans (d.initial _ t),
    (p.row _ (by omega)).symm.trans d.small,(p.row _ (by omega)).symm.trans d.long,
    fun e => (p.row _ (by omega)).symm.trans (d.second e),?_⟩
  intro e
  rw [←p.row _ (l.trans a),←p.addr _ (l.trans a),
    ←p.addr _ ((cell_mono le_rfl (Nat.sub_le m 1)).trans (l.trans a)),d.more e]

theorem Later.move (d : Later B u) (p : Front B E u n) (a : 2≤n) :
    Later E u := by
  obtain ⟨v,l,r,c⟩ := d.base
  refine ⟨by rw [←p.row _ (by omega : 1≤n)];exact d.header,v,l,?_⟩
  rw [←p.row _ a,←p.old _ l]
  exact ⟨r,c⟩

theorem Last.move (d : Last m B u i k) (p : Front B E u n) (a : peak m i ≤ n) (e : n≤k) :
    Last m E u i n := by
  rcases d with ⟨q,b⟩|⟨v,j,f,h,j0,l⟩
  · exact .inl ⟨by rwa [←p.row _ a],fun r => by rw [←p.row _ r];exact b (r.trans e)⟩
  refine .inr ⟨v,j,f,h.move (p.low a),j0.move (p.low ((Nat.le_succ (top m i)).trans a)),?_⟩
  intro d
  rw [←p.row _ d,←p.old _ (h.wire.terminal rfl)]
  exact l (d.trans e)

theorem Panel.move (d : Panel m B u k) (p : Front B E u n) (a : top m 1≤n) (e : n≤k) :
    Panel m E u n where
  long := a
  home l := (d.home l).move p a
  later l := (d.later l).move p (by rw [top_one] at a;omega)
  ordinary i s t l r := by
    obtain ⟨v,j,f,h⟩ := d.ordinary i s t (l.trans e) r
    exact ⟨v,j,f,h.move (p.low l)⟩
  last _ l := (d.last _ (l.trans e)).move p l e

def SameRows (X Y : Diagram) (n : ℕ) :=
  n ≤ X.length ∧ n ≤ Y.length ∧ ∀ i, 0 < i → i≤n → line X i=line Y i

namespace SameRows
theorem refl (e : n≤X.length) : SameRows X X n := ⟨e,e,fun _ _ _ => rfl⟩
theorem symm (e : SameRows X Y n) : SameRows Y X n := ⟨e.2.1,e.1,fun _ p l => (e.2.2 _ p l).symm⟩
theorem trans (e : SameRows X Y n) (p : SameRows Y Z n) : SameRows X Z n :=
  ⟨e.1,p.2.1,fun _ a l => (e.2.2 _ a l).trans (p.2.2 _ a l)⟩
theorem low (e : SameRows X Y n) (l : k≤n) : SameRows X Y k :=
  ⟨l.trans e.1,l.trans e.2.1,fun _ a b => e.2.2 _ a (b.trans l)⟩
theorem of_prefix (a : X <+: Y) (l : n≤X.length) : SameRows X Y n :=
  ⟨l,l.trans a.length_le,fun _ p t => (lineInitial a (t.trans l) p).symm⟩
theorem take (l : n≤X.length) : SameRows X (X.take n) n :=
  (of_prefix (List.take_prefix n X) (by simp [l])).symm
end SameRows

theorem Physical.le (p : Physical X A n) (a : i≤n) : A.atN i ≤ X.length :=
  (p.track.between a le_rfl).le.trans p.limit

theorem Physical.move (d : Physical X (B u) k) (p : Front B E u n) (e : n≤k)
    (r : SameRows X Y ((B u).atN n)) : Physical Y (E u) n := by
  have q := d.track.slice e
  refine ⟨⟨?_⟩,by rw [←p.addr _ le_rfl];exact r.2.1,?_⟩
  · intro i l
    have a := q.edge i l
    rw [←p.addr _ l,←p.addr _ l.le]
    have h := (q.between l le_rfl).le
    exact ⟨a.lt,h.trans r.2.1,by rw [←r.2.2 _ (Nat.zero_lt_of_lt a.lt) h,a.father]⟩
  intro i l t
  rw [←p.row _ t,←p.addr _ t,d.row _ l (t.trans e)]
  exact r.2.2 _ (q.pos l t) (q.between t le_rfl).le

theorem Segment.move (d : Segment m B X u k) (p : Front B E u n) (a : top m 1 ≤ n)
    (e : n≤k) (r : SameRows X Y ((B u).atN n)) : Segment m E Y u n :=
  ⟨d.profile.move p a e,d.path.move p e r⟩

end GapStudy.Station
