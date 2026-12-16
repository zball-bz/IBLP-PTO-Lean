import YNext.MultiPair

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

structure PairEdit (m : ℕ) (s d : B.O) (i : B.N) : Prop where
  pair : LastPair s i
  same : sheet d=sheet s
  frame : Framed m d
  keep : EarlierPair m s d i
  gap : Margin s i (stamp m d i)
  adjacent : Adj (stamp m d i) (stamp m d (tip B.A (sheet s)))
  allowed : Allows (stamp m d i).owner (stamp m d i).digit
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
      fun t => (b.pair.pos.ne' (t.resolve_right b.pair.cont)).elim,b.allowed⟩
  have e := (b.adjacent.beforeOne b.blue).2.2
  refine ⟨.inr ⟨b.blue,b.pair.blue⟩,fun t => ?_,?_⟩
  · have g := a₀.begins b.pair.adj.right t
    have y := g.2.2.symm.trans (b.pair.one a₀)
    contradiction
  rw [←b.adjacent.1,←e];exact b.allowed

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
  · rw [b.same,w,x];exact u.matchFee
  intro k l
  rw [b.same] at l
  rw [b.same,w,b.keep _ g.1 (g.2.2.2.2.trans v)]
  rcases (a₀.stem.between l b.pair.adj.left v).eq_or_lt with p|p
  · subst k;exact .inr ⟨(b.gap _ l).1.1,(b.gap _ l).2 z⟩
  rw [b.keep _ l.right p];exact u.child _ l

theorem lawful : Lawful m d :=
  ⟨b.frame,by rw [b.same];exact a₀.live,by rw [b.same];exact a₀.normal,
    fun _ => b.node a₀,fun _ _ => b.line a₀,fun _ => b.link a₀⟩

end PairEdit

#print axioms PairEdit.lawful

theorem choose_label (P : Y→Prop) [DecidablePred P] (a : Def B.H Γ P)
    (b : Seen B Γ t₁) (c : Seen B Γ t₂) :
    Seen B Γ (fun y => if P y then t₁ y else t₂ y) := by
  let f := fun y => if P y then packet (t₁ y) else packet (t₂ y)
  have t : Object B Γ f := by
    refine makeObj ?_
    intro J Δ π u v e
    have g := a.comp _ u
    have x := (send b).comp _ u
    have q := (send c).comp _ u
    refine ((g.and (equal x e)).or (g.neg.and (equal q e))).congr ?_
    intro z
    simp only [comp_apply,f]
    split <;> simp_all only [not_false_eq_true,true_and,false_and,or_false,false_or,not_true_eq_false]
  have y := recover t m
  have r : (fun y => tag B m (f y))=(fun y => if P y then t₁ y else t₂ y) := by
    funext z;unfold f;split <;> exact packet_tag _
  rw [←r];exact y

def putTwo (s : B.O) (i : B.N) (U V : Moment B (m+1)) (j : B.N) :=
  if j=i then U else if j=tip B.A (sheet s) then V else stamp m s j

theorem write_two (s : B.O) (i : B.N) (U V : Moment B (m+1)) :
    CanStamp (sheet s) (putTwo s i U V) := by
  apply canStamp_of
  intro Y Γ x l
  simp only [comp_def,putTwo]
  refine choose_label (fun z => x z=i) ?_ (Seen.fixed U) (choose_label
    (fun z => x z=tip B.A (sheet s)) ?_ (Seen.fixed V) ?_)
  all_goals vector_form

theorem reshape_pair (a : Lawful m s) (t : LastPair s i)
    (e : Promote U (stamp m s i)) (w : Margin s i U)
    (p : Adj U V) (l : U.slot=0) (z : V.slot=1)
    (ok : Allows U.owner U.digit) :
    ∃ d, Dropped m s d i ∧ stamp m d i=U ∧ stamp m d (tip B.A (sheet s))=V := by
  obtain ⟨d,q,u,v⟩ := (write_two s i U V).make a.stem
  have h : stamp m d i=U := (v i t.adj.left).trans (if_pos rfl)
  have j : stamp m d (tip B.A (sheet s))=V := by
    rw [v _ a.stem.top,putTwo,if_neg t.adj.lt.ne',if_pos rfl]
  have b : EarlierPair m s d i := by
    intro j l p
    rw [v _ l,putTwo,if_neg p.ne,if_neg (p.trans t.adj.lt).ne]
  have x : PairEdit m s d i := ⟨t,u,q,b,by rw [h];exact w,by rw [h,j];exact p,
    by rw [h];exact ok,by rw [h,l],by rw [j,z]⟩
  exact ⟨d,⟨t,x.lawful a,u,b,by rw [h];exact e⟩,h,j⟩

#print axioms reshape_pair
end
end YNext.Inside.Language.Multi
