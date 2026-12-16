import YNext.GameReflect

/-! An unrestricted game at a bounded owner, and the version of
the reflected supplier test that only uses the physical prefix. -/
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

variable {E : Exchange B} {δ : Hull.Gate B} {a b c : Ord B}

open Hull (Low Rich Core)


def roof (m : ℕ) (a : Ord B) : Moment B (m+1) := ⟨a,Fin.last m,a,2,le_rfl⟩

theorem Lawful.ceiling (v : Lawful m s) (b : (stamp m s (tip B.A (sheet s))).owner≤a) :
    Under (roof m a) s := by
  refine Under.of_last v ?_ ?_
  · rcases b.lt_or_eq with l|l
    · exact Moment.early_owner l
    have e := v.stem.top
    rcases (Fin.le_last (stamp m s (tip B.A (sheet s))).band).lt_or_eq with f|f
    · exact Moment.early_band l f
    rcases ((stamp m s (tip B.A (sheet s))).below.trans b).lt_or_eq with d|d
    · exact Moment.early_digit l f d
    refine Moment.early_slot l f d ?_
    change _<(2:Fin 3)
    rcases (v.tone e).choose with q|q <;> rw [q] <;> decide
  intro z
  rcases b.lt_or_eq with l|l
  · exact .inl l
  right
  refine ⟨l,?_⟩
  rcases (Fin.le_last (stamp m s (rho B.A (sheet s) (tip B.A (sheet s)))).band).lt_or_eq with e|e
  · exact .inl e
  have w := v.ray_owner (v.route.link _ v.stem.top z).stack
  exact .inr ⟨e,(Moment.below _).trans (w.le.trans b)⟩

theorem Locked.equivalent (x : Locked T R δ) (z : Game T R) (q : Linked (rise δ) m s d) :
    Clear T R s ↔ Clear T R d := by
  have y : (rise δ).shiftTime (roof m δ.val)=roof m (brim B) := by
    apply Moment.equal
    · exact (rise δ).move
    · rfl
    · exact ((rise_ready (U:=roof m δ.val) (δ:=δ)).mpr le_rfl).digit.trans (rise δ).move
    rfl
  have u := x.vertical z (roof m δ.val) le_rfl _ _ q
  rw [y,z.read,z.read] at u
  exact ⟨fun p => (u.mp ⟨p.1.ceiling (rise_ready.mp (q.ready _ p.1.stem.top)),p⟩).2,
    fun p => (u.mpr ⟨p.1.ceiling (Canonical.le_height B.H _),p⟩).2⟩

theorem Locked.lower (x : Locked T R δ) (z : Game T R) (a₀ : Clear T R d) (v : Low δ d) :
    ∃ s, Linked (rise δ) m s d ∧ Clear T R s := by
  obtain ⟨s,e⟩ := low_present x.rich.toCore a₀.1 v
  exact ⟨s,e,(x.equivalent z e).mpr a₀⟩

theorem Fixed.bound (w : Fixed δ m s k d) (a₀ : Lawful m s) (t : Lawful m d)
    (c : Gate B.A k (sheet s)) (v : Supply B.A k (sheet s) (sheet d))
    (u : (stamp m s (P B.A k)).owner≤δ.val) :
    Under ((rise δ).shiftTime (stamp m s (P B.A k))) d := by
  have q := a₀.stem.parent _ c.cut c.pos
  have e := a₀.advance q
  have p := rise_ready.mpr ((Moment.owner_le e.le).trans u)
  have b := rise_ready.mpr u
  have h := v.endAt
  have r := (congrArg (stamp m d) h).trans (w _ q.left q.lt)
  refine Under.of_last t (r.trans_lt ((p.lt b).mpr e)) fun z => ?_
  have f := v.pending.mp z
  have g := (a₀.route.link _ q.left f).dest a₀.route
  have y := c.old (c.hotBelow a₀.route q.left f q.lt).2
  have m₀ := w _ g.1 (g.2.2.2.2.trans q.lt)
  rw [y] at m₀
  rw [r,v.dest z,m₀]
  have l := rise_ready.mpr ((a₀.ray_owner (a₀.route.link _ q.left f).stack).le.trans (rise_ready.mp p))
  exact (p.bound l b).mpr (a₀.child_bound q f)

theorem Locked.call (x : Locked T R δ) (z : Game T R) (a₀ : Lawful m s)
    (c : Gate B.A k (sheet s)) (v : Supply B.A k (sheet s) (sheet d))
    (u : (stamp m s (P B.A k)).owner≤δ.val) (t : Clear T R d) (w : Fixed δ m s k d) :
    ∃ g, sheet g=sheet d ∧ Call R s k g :=
  x.supply z a₀ c v u ((z.read _ _).mpr ⟨w.bound a₀ t.1 c v u,t⟩) w

#print axioms Locked.lower
#print axioms Locked.call
end
end YNext.Inside.Language
