import YNext.MultiSolo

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
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)


/-! Replace the single last red marker and keep the entire
physical board. Only its immediate incoming margin needs checking. -/
structure SoloEdit (m : ℕ) (s d : B.O) : Prop where
  last : Single s
  same : sheet d=sheet s
  frame : Framed m d
  keep : EarlierPair m s d (tip B.A (sheet s))
  gap : Margin s (tip B.A (sheet s)) (stamp m d (tip B.A (sheet s)))
  allowed : Allows (stamp m d (tip B.A (sheet s))).owner (stamp m d (tip B.A (sheet s))).digit
  red : (stamp m d (tip B.A (sheet s))).slot=0

namespace SoloEdit
variable (b : SoloEdit m s d) (a₀ : Lawful m s)
include b a₀

theorem node (e : listed d j) : PointOK m d j := by
  rw [listed,b.same] at e
  rw [PointOK,b.same]
  rcases (a₀.stem.max _ e).lt_or_eq with l|rfl
  · rw [b.keep _ e l];exact a₀.node _ e
  exact ⟨.inl ⟨b.red,b.last.red⟩,
    fun t => (b.last.pos.ne' (t.resolve_right b.last.cont)).elim,b.allowed⟩

theorem line (u : edge B.A (sheet d) j k) : LineOK m d j k := by
  rw [b.same] at u
  rw [LineOK,b.same]
  rcases (a₀.stem.max _ u.right).lt_or_eq with l|rfl
  · rw [b.keep _ u.left (u.lt.trans l),b.keep _ u.right l]
    exact a₀.edge _ _ u
  rw [b.keep _ u.left u.lt]
  exact ⟨fun t => (b.last.cont t).elim,fun _ => (b.gap _ u).1⟩

theorem link (n : listed d j) (z : hot B.A (sheet d) j) : LinkOK m d j := by
  rw [listed,b.same] at n
  rw [b.same] at z
  have v := b.last.earlier a₀ n z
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
  rcases (a₀.stem.max _ l.right).eq_or_lt with p|p
  · subst k;exact .inr ⟨(b.gap _ l).1.1,(b.gap _ l).2 z⟩
  rw [b.keep _ l.right p];exact u.child _ l

theorem lawful : Lawful m d :=
  ⟨b.frame,by rw [b.same];exact a₀.live,by rw [b.same];exact a₀.normal,
    fun _ => b.node a₀,fun _ _ => b.line a₀,fun _ => b.link a₀⟩


end SoloEdit

theorem reshape_single (a : Lawful m s) (t : Single s)
    (e : Promote U (stamp m s (tip B.A (sheet s)))) (w : Margin s (tip B.A (sheet s)) U)
    (l : U.slot=0) (ok : Allows U.owner U.digit) :
    ∃ d, Solo m s d ∧ stamp m d (tip B.A (sheet s))=U := by
  obtain ⟨d,q,u,v⟩ := lay s (tip B.A (sheet s)) U a.stem
  have h : stamp m d (tip B.A (sheet s))=U :=
    (v _ (by rw [listed,u];exact a.stem.top)).trans (if_pos rfl)
  have b : EarlierPair m s d (tip B.A (sheet s)) :=
    fun i n p => (v _ (by rw [listed,u];exact n)).trans (if_neg p.ne)
  have x : SoloEdit m s d := ⟨t,u,q,b,by rw [h];exact w,
    by rw [h];exact ok,by rw [h,l]⟩
  exact ⟨d,⟨t,x.lawful a,u,b,by rw [h];exact e⟩,h⟩

#print axioms SoloEdit.lawful
#print axioms reshape_single
end
end YNext.Inside.Language.Multi
