import Station.Read

/-! Converting the finite derivation to an actual path consisting of
index-one steps. The landing coordinate can be supplied separately. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext
variable {m s i j t u v w k l n x y : ℕ} {f g F G : Fn} {B : Book}
  {X Y : Diagram} {r q : Line}

structure Launcher (m : ℕ) (B : Book) (s v j : ℕ) (G : Fn) (X : Diagram) (r : Line) : Prop where
  ok : OK X r
  room : Room m B X v j
  old : ∀ x, x<wall m j → G x=(B v).atN x
  start : ∀ ⦃u i f⦄, Direct m B s u i v j f → ∃ q, Seek X r q ∧ Signal m B s u i v f G q

theorem Launcher.begin (ok : OK X ((B v).row (cell m j s))) (p : Room m B X v j) :
    Launcher m B s v j (B v).atN X ((B v).row (cell m j s)) :=
  ⟨ok,p,fun _ _ => rfl,fun _ _ _ d => ⟨_,.refl _,d.signal⟩⟩

theorem Walk.seek (p : Walk m B s u i v j f) (a : Launcher m B s v j G X r) :
    ∃ q, Seek X r q ∧ Signal m B s u i v f G q := by
  induction p with
  | row h => exact a.start h
  | read p d l ih =>
    obtain ⟨q,e,t⟩ := ih a
    have ok := a.ok.read e.reads
    obtain ⟨s,b⟩ := ok.rewind (by rw [t.cut];exact t.input ok)
    exact ⟨s,e.trans (.one b),a.room.read p.loose t b a.old d l⟩
  | shift p d l ih =>
    obtain ⟨q,e,t⟩ := ih a
    have ok := a.ok.read e.reads
    obtain ⟨s,b⟩ := ok.rewind (by rw [t.cut];exact t.input ok)
    exact ⟨s,e.trans (.one b),a.room.slide p.loose t b a.old d l⟩
  | replace p e ih =>
    obtain ⟨q,t,b⟩ := ih a
    exact ⟨q,t,b.change e p.loose.grade⟩

/-- A later diagram reached with all physical rows below n untouched. -/
structure Ends (X : Diagram) (n : ℕ) (Y : Diagram) (r : Line) : Prop where
  original : Path D X
  early : Y <+: X
  index : Y.length+1=n
  goes : Path X (Y++[r])

namespace Ends
theorem ok (e : Ends X n Y r) : OK Y r := e.original.trans e.goes

theorem kept (e : Ends X n Y r) (l : i<n) : SameRows X Y i :=
  (SameRows.of_prefix e.early (by have := e.index;omega)).symm

theorem seek (e : Ends X n Y r) (p : Seek Y r q) : Ends X n Y q :=
  ⟨e.original,e.early,e.index,e.goes.trans p.reads⟩

theorem step (e : Ends X n Y r) (p : Rewind Y r q) : Ends X n Y q := e.seek (.one p)

theorem init (a : Path D X) (b : 0<n) (l : n≤X.length) :
    Ends X n (X.take (n-1)) (line X n) := by
  have d : n-1<X.length := by omega
  have c : X.take (n-1)++[line X n] = X.take n := by
    have t := List.take_succ_eq_append_getElem d
    rw [Nat.sub_add_cancel b] at t
    rw [t,line,List.getElem?_eq_getElem d,Option.getD_some]
  exact ⟨a,List.take_prefix _ _,by rw [List.length_take,Nat.min_eq_left d.le];omega,
    by rw [c];exact Path.ofPrefix (List.take_prefix _ _)⟩

end Ends

theorem Trail.expose (h : Trail m B X v n) (d : Edge m B s u i v j f)
    (l : cell m j s≤n) :
    ∃ Y r, Ends X ((B v).atN (cell m j s)) Y r ∧ Signal m B s u i v f (B v).atN r := by
  have p : 0<cell m j s := by have := cell_pos m j s;omega
  have b := Ends.init h.std (h.track.pos p l) (h.support l)
  rw [← h.final.path.row _ p l] at b
  have a := wall_lt m j s
  have z := h.track.strict ((Nat.sub_le _ 1).trans_lt a) l
  have q := h.room (a.le.trans l) (b.kept z)
  obtain ⟨r,c,t⟩ := d.walk.seek (Launcher.begin b.ok q)
  exact ⟨_,r,b.seek c,t⟩

#print axioms Trail.expose
end GapStudy.Station
