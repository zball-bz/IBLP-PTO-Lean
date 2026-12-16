import YNext.GamePairMargin

/-! Earlier and later cuts use the same numerical move. The pair
is always cold, hence no inserted marker depends on the moved
digits, including when the supplied terminal marker changes. -/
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
    game_form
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
end YNext.Inside.Language
