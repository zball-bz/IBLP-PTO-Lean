import YNext.MultiEnter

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


theorem low_edge (a : Lawful m g) (b : Lawful m f)
    (t : Step B.A (sheet s) k (sheet g) (sheet f)) (u : edge B.A (sheet f) j i)
    (l : i<φ B.A k (P B.A k)) : edge B.A (sheet g) j i := by
  refine a.stem.immediate ((t.low _ (u.lt.trans l)).on.mpr u.left) ((t.low _ l).on.mpr u.right)
    u.lt (fun x v e => ?_)
  exact b.stem.tight _ _ _ u ((t.low _ (e.trans l)).on.mp v) e

theorem low_margin (a : Lawful m g) (b : Lawful m f)
    (t : Step B.A (sheet s) k (sheet g) (sheet f)) (l : i<φ B.A k (P B.A k))
    (n : ¬start B.A (sheet g) i) (e : EarlierPair m g f i) :
    Margin f i (stamp m g i) := by
  intro j u
  have v := low_edge a b t u l
  rw [e _ v.left u.lt]
  refine ⟨(a.edge _ _ v).2 n,?_⟩
  intro z
  have c := (t.low _ (u.lt.trans l)).symm
  have w := (c.hot u.left).mp z
  have h := (a.route.link _ v.left w).dest a.route
  rw [c.rho u.left z,e _ h.1 (h.2.2.2.2.trans u.lt)]
  exact ((a.link _ v.left w).child _ v).here ((a.edge _ _ v).2 n).1

namespace Dropped
variable (b : Dropped m s d i) (t : Use m s k h f) (x : sheet h=sheet g)
include b t x

theorem same_move : Step B.A (sheet d) k (sheet g) (sheet f) := by
  rw [b.same,←x];exact t.step

theorem margin_moved (a : Lawful m s) (z : Lawful m g) (p : Offer m d k g)
    (v : EarlierPair m g h (φ B.A k i)) : Margin f (φ B.A k i) (stamp m d i) := by
  rcases le_or_gt (P B.A k) i with l|l
  · exact t.margin_high a l b.pair.adj.left b.pair.cont b.lower (b.last.zero b.lawful) (b.margin a)
  have r := p.2.1.low.point i b.last.adj.left l
  have u := p.1.strict b.last.adj.left p.1.cut l
  rw [←p.2.2 _ b.last.adj.left l]
  refine low_margin z t.legal (b.same_move t x) u (mt r.start.mp b.last.cont) ?_
  intro j n q
  have y : listed h j := by unfold listed;rw [x];exact n
  have c := q.trans u
  rw [t.low _ c ((t.step.low _ c).on.mp y),v j n q]

theorem next_pair (a : Lawful m s) (z : Lawful m g) (p : Offer m d k g)
    (v : EarlierPair m g h (φ B.A k i)) :
    ∃ l, Dropped m f l (φ B.A k i) ∧ stamp m l (φ B.A k i)=stamp m d i ∧
      stamp m l (tip B.A (sheet f))=stamp m d (tip B.A (sheet s)) := by
  have q := b.pair.image a t
  have y := b.margin_moved t x a z p v
  have e := b.last.follows b.lawful
  have o := b.last.one b.lawful
  rw [b.same] at e o
  exact reshape_pair t.legal q (by rw [t.old _ b.pair.adj.left];exact b.lower)
    y e (b.last.zero b.lawful) o (b.lawful.valid b.last.adj.left)

end Dropped
#print axioms Dropped.next_pair

namespace Dropped
variable (b : Dropped m s d i) (t : Use m s k h f) (z : Dropped m f l (φ B.A k i))

theorem ends (p : LastPair s i) (u : Use m s k h f) :
    tip B.A (sheet f)=φ B.A k (tip B.A (sheet s)) := by
  rw [u.reply.track.tip,width_cold p.idle,add_zero]

include b t z

theorem move_all (a : Lawful m s) (e : stamp m l (φ B.A k i)=stamp m d i)
    (o : stamp m l (tip B.A (sheet f))=stamp m d (tip B.A (sheet s))) :
    Moved m d k l := by
  intro j n
  rw [listed,b.same] at n
  rcases lt_or_ge j i with p|p
  · rw [z.keep _ (t.reply.track.icon n).marked (t.reply.gate.strict n b.pair.adj.left p),
      t.old _ n,b.keep _ n p]
  rcases b.pair.tail a n p with rfl|rfl
  · exact e
  rw [←ends b.pair t];exact o

theorem low_part (a : Lawful m s) (p : Offer m d k g) (x : sheet h=sheet g)
    (v : EarlierPair m g h (φ B.A k i)) (e : stamp m l (φ B.A k i)=stamp m d i) :
    Copies m k g l := by
  intro j w n
  have y := t.reply.gate
  have u : listed f j := by unfold listed;rw [←z.same];exact n
  have h₀ : listed g j := by unfold listed;rw [←x];exact (t.step.low _ w).on.mpr u
  rcases lt_or_ge j (φ B.A k i) with r|r
  · rw [z.keep _ u r,t.low _ w u,v _ h₀ r]
  have c := y.mono y.cut a.stem.top t.reply.last
  have q := (w.trans_le c).trans_eq (ends b.pair t).symm
  have q₀ := le_antisymm (t.legal.stem.tight _ _ _ z.pair.adj u q) r
  have i₀ : i<P B.A k :=
    lt_of_not_ge (fun z => (r.trans_lt w).not_ge (y.mono y.cut b.pair.adj.left z))
  rw [q₀,e,p.2.2 _ b.last.adj.left i₀]

theorem insertion (a : Lawful m s) : Fill m d k l := by
  intro j n y u p v w
  rw [listed,b.same] at n
  rw [b.same] at u
  rw [b.same,z.same] at w
  rw [b.same,z.same]
  have e := b.pair.before a n u
  have r := t.reply
  have x := r.track.present n y w
  have hi := (add_le_add_right (w.trans (r.track.distance n y)) (φ B.A k j)).trans_lt
    (r.gate.disjoint y e)
  have h₀ := (a.route.link _ n u).dest a.route
  have q₀ := w.trans_eq (width_hot u)
  have o : listed f (part B.A k (sheet s) (sheet f) (rho B.A (sheet s) j) p) :=
    (r.arc h₀.1 h₀.2.1).marked (q₀.trans (add_right_more _ _ _))
  have c := (r.part_before h₀.1 h₀.2.1 q₀).trans (r.gate.strict h₀.1 b.pair.adj.left
    (h₀.2.2.2.2.trans e))
  rw [b.keep _ n e,z.keep _ o c,z.keep _ x hi]
  exact t.put _ n y u p v w

omit z in
theorem update (a : Lawful m s) (p : Offer m d k g) (a₀ : Lawful m g)
    (x : sheet h=sheet g) (v : EarlierPair m g h (φ B.A k i)) :
    ∃ l, Use m d k g l ∧ Dropped m f l (φ B.A k i) := by
  obtain ⟨l,q,e,u⟩ := b.next_pair t x a a₀ p v
  exact ⟨l,⟨by rw [q.same];exact b.same_move t x,q.lawful,b.low_part t q a p x v e,
    b.move_all t q a e u,b.insertion t q a⟩,q⟩

omit t z in
theorem clear (a : Clear T R s) (y : Game T R) : Clear T R d := by
  refine clear_reflect (M:=fun d s => ∃ i, Dropped m s d i) ?_ ⟨_,b⟩ a b.lawful ?_ ?_
  · apply y.internal
    intro Y Γ u h v
    vector_game
  · rintro d s ⟨i,e⟩
    rw [e.same]
  rintro d s ⟨i,b⟩ u k g c
  obtain ⟨h,e,x,v⟩ := b.change_call u.1 y c
  obtain ⟨f,t,z⟩ := u.play e
  obtain ⟨l,q,p⟩ := b.update t u.1 c.1 (y.fits c.2).1 x v
  exact ⟨l,f,q,⟨_,p⟩,z⟩

end Dropped
#print axioms Dropped.update
#print axioms Dropped.clear
end
end YNext.Inside.Language.Multi
