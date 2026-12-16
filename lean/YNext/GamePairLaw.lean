import YNext.GamePair

/-! Verification of the changed marks. The only check across the
unchanged prefix is the margin at the first of the two points. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)


structure PairEdit (m : ℕ) (s d : B.O) (i : B.N) : Prop where
  pair : LastPair s i
  same : sheet d=sheet s
  frame : Framed m d
  keep : EarlierPair m s d i
  gap : Margin s i (stamp m d i)
  adjacent : Adj (stamp m d i) (stamp m d (tip B.A (sheet s)))
  red : (stamp m d i).slot=0
  blue : (stamp m d (tip B.A (sheet s))).slot=1

namespace PairEdit
variable (b : PairEdit m s d i) (a₀ : Lawful m s)
include b a₀

theorem node (e : listed d j) : PointOK m d j := by
  rw [listed,b.same] at e
  rw [PointOK,b.same]
  rcases lt_or_ge j i with l|l
  · rw [b.keep _ e l];exact a₀.node _ e
  rcases b.pair.tail a₀ e l with rfl|rfl
  · exact ⟨.inl ⟨b.red,(a₀.tone b.pair.adj.left).zero.mp (b.pair.zero a₀)⟩,
      fun t => (b.pair.pos.ne' (t.resolve_right b.pair.cont)).elim⟩
  refine ⟨.inr ⟨b.blue,b.pair.blue⟩,fun t => ?_⟩
  have g := (a₀.node _ b.pair.adj.right).2 t
  have y := g.2.2.symm.trans (b.pair.one a₀)
  contradiction

theorem line (u : edge B.A (sheet d) j k) : LineOK m d j k := by
  rw [b.same] at u
  rw [LineOK,b.same]
  rcases lt_or_ge k i with l|l
  · rw [b.keep _ u.left (u.lt.trans l),b.keep _ u.right l]
    exact a₀.edge _ _ u
  rcases b.pair.tail a₀ u.right l with rfl|rfl
  · rw [b.keep _ u.left u.lt]
    exact ⟨fun t => (b.pair.cont t).elim,fun _ => (b.gap _ u).1⟩
  have e := u.qeq.symm.trans b.pair.adj.qeq
  rw [e]
  exact ⟨fun h => ((b.pair.follows a₀).1.not_lt ((a₀.edge _ _ b.pair.adj).1 h)).elim,
    fun _ => b.adjacent⟩

theorem link (n : listed d j) (z : hot B.A (sheet d) j) : LinkOK m d j := by
  rw [listed,b.same] at n
  rw [b.same] at z
  have v := b.pair.before a₀ n z
  have h := a₀.route.link _ n z
  have u := a₀.link _ n z
  have w := b.keep _ n v
  have x := b.keep _ h.source.left (h.pLt.trans v)
  have y := b.keep _ h.source.right (h.eLt.trans v)
  have g := h.dest a₀.route
  constructor
  · rw [b.same];exact u.cont
  · rw [b.same,w,y];exact u.early
  · rw [b.same,w,x];exact u.band
  · rw [b.same,w,x];exact u.slot
  · rw [b.same,w,x];exact u.red
  intro k l
  rw [b.same] at l
  rw [b.same,b.keep _ g.1 (g.2.2.2.2.trans v)]
  rcases (a₀.stem.between l b.pair.adj.left v).eq_or_lt with p|p
  · subst k;exact (b.gap _ l).2 z
  rw [b.keep _ l.right p];exact u.child _ l

theorem lawful : Lawful m d :=
  ⟨b.frame,by rw [b.same];exact a₀.live,by rw [b.same];exact a₀.normal,
    fun _ => b.node a₀,fun _ _ => b.line a₀,fun _ => b.link a₀⟩

end PairEdit

#print axioms PairEdit.lawful
end
end YNext.Inside.Language
