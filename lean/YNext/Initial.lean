import YNext.Ports

/-! Passing to literal prefixes. All ancestry assertions are local to
the row at their right endpoint, including the no-return clause. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

theorem Site.lift (a : Site X i) (e : X <+: Y) : Site Y i :=
  ⟨a.1,a.2.trans e.length_le⟩

theorem Straight.trim (a : Straight X r n) (e : Y <+: X) (l : n ≤ Y.length) :
    Straight Y r n := by
  have move {x y} (s : Qedge X x y) (p : Under X y n) : Qedge Y x y := by
    have b := p.le.trans l
    exact ⟨s.lt,b,by rw [←lineInitial e b (Nat.zero_lt_of_lt s.lt),s.father]⟩
  refine ⟨a.sh,a.kind,⟨fun j h => move (a.front.edge j h) ?_⟩,
    ⟨fun j h => move (a.back.edge j h) ?_⟩,fun _ m => (a.filled _ m).trim e l⟩
  · exact a.filled _ (a.left h)
  exact a.reach h

theorem Audit.trim (a : Audit X) (e : Y <+: X) : Audit Y := by
  have eq {i} (g : Site Y i) : line Y i = line X i := (lineInitial e g.2 g.1).symm
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j k h p q
    rcases h.le.eq_or_lt with rfl|b
    · rw [show j=i by omega];exact .refl
    obtain ⟨_,_,g⟩ := h.last b
    exact (a.tree (h.extend e) p q).trim e (q.trans g.bound)
  · intro i g
    rw [eq g]
    exact (a.row (g.lift e)).trim e g.2
  · intro i t g p l
    rw [eq g] at l ⊢
    have b := a.row (g.lift e)
    have f : Site Y ((line X i).dst t) :=
      ⟨(b.atPos p l.le).1,(b.tail l).le.trans g.2⟩
    rw [eq f]
    exact a.ports (g.lift e) p l
  · intro i g h
    rw [eq g] at h ⊢
    have b := a.row (g.lift e)
    have f : Site Y (line X i).pivot := ⟨(b.pin h).1,b.sh.pivotLt.le.trans g.2⟩
    rw [eq f]
    exact a.cuts (g.lift e) h
  · intro i j g p l u
    rw [eq g] at p u ⊢
    have b := a.row (g.lift e)
    rw [eq (show Site Y j from ⟨(b.pin p).1.trans_le u.le,l⟩)]
    exact a.wall (g.lift e) p (l.trans e.length_le) (u.extend e)
  · intro i j g p d l
    rw [eq g] at p d ⊢
    have b := a.row (g.lift e)
    have k := (b.atPos (by decide : 0<1) (by omega)).1
    rw [eq (show Site Y j from ⟨k.trans_le d,l.le.trans g.2⟩)]
    exact a.earlier (g.lift e) p d l
  · intro i g p l h
    rw [eq g] at p l h ⊢
    have b := a.row (g.lift e)
    rw [eq (show Site Y (line X i).father from ⟨l,b.sh.left.le.trans g.2⟩)] at h ⊢
    exact a.low (g.lift e) p l h
  intro i j g p l o t
  unfold Visit
  rw [eq g] at p t ⊢
  rw [eq (show Site Y j from ⟨g.1.trans_le o.le,l⟩)] at t ⊢
  obtain ⟨q,r,v,b⟩ := a.visit (g.lift e) p (l.trans e.length_le) (o.extend e) t
  exact ⟨q,r,v,fun _ u k h => (b _ u (k.trans e.length_le) (h.extend e)).trim e k⟩

structure Cut (X : Diagram) : Prop extends Audit X, Frame X

theorem Audit.start (a : Audit X) (s : WF030.Sound X) (p : 0 < (active X).pivot) : Cut X :=
  ⟨a,s.ready p,s.rows⟩

namespace Cut
variable (a : Cut X)
include a
local notation "C" => active X

theorem top : Straight X C X.length := by
  rw [←activeLine]
  exact a.row ⟨Nat.zero_lt_of_lt a.room,le_rfl⟩

theorem allUnder (l : (C).pivot ≤ i) (b : i ≤ X.length) : Under X (C).pivot i :=
  a.tree a.top.root l b

theorem live (l : (C).pivot ≤ i) (b : i ≤ X.length) : Site X i :=
  ⟨a.pos.trans_le l,b⟩

theorem dist (p : 0<t) (l : t<dim C) :
    dim (line X ((C).dst t))=t ∧ OpenTop (line X ((C).dst t)) := by
  have e := a.ports (i:=X.length) (t:=t) ⟨Nat.zero_lt_of_lt a.room,le_rfl⟩ p (by rw [activeLine];exact l)
  rwa [activeLine] at e

theorem side (p : 0<dim C) :
    Matches C (line X (C).pivot) ∧
      (dim (line X (C).pivot)=dim C → OpenTop (line X (C).pivot)) := by
  have e := a.cuts (i:=X.length) ⟨Nat.zero_lt_of_lt a.room,le_rfl⟩ (by rw [activeLine];exact p)
  rwa [activeLine] at e

theorem block (p : 0<dim C) (l : (C).pivot ≤ i) (b : i ≤ X.length) :
    ¬ Used (line X i) (C).minPt := by
  have e := a.wall (i:=X.length) ⟨Nat.zero_lt_of_lt a.room,le_rfl⟩
    (by rw [activeLine];exact p) b (by rw [activeLine];exact a.allUnder l b)
  rwa [activeLine] at e

theorem wallTop (h : Site X i) (p : 0<dim (line X i)) (l : Under X (line X i).pivot X.length) :
    ¬ Used C (line X i).minPt := by
  have e := a.wall h p le_rfl l
  rwa [activeLine] at e

theorem prior (p : 2 ≤ dim C) (d : (C).dst 1 ≤ j) (l : j < X.length) :
    ¬ Used (line X j) (headPt C) := by
  have e := a.earlier (i:=X.length) ⟨Nat.zero_lt_of_lt a.room,le_rfl⟩
    (by rw [activeLine];exact p) (by rw [activeLine];exact d) l
  rwa [activeLine] at e

theorem lastLow (d : dim C ≤ 1) (l : 0<(C).father) (g : 2≤dim (line X (C).father)) :
    OpenTop (line X (C).father) := by
  have e := a.low (i:=X.length) ⟨Nat.zero_lt_of_lt a.room,le_rfl⟩ (by rw [activeLine];exact d)
    (by rw [activeLine];exact l) (by rw [activeLine];exact g)
  rwa [activeLine] at e

end Cut
#print axioms Audit.trim
#print axioms Cut.block
end YNext
