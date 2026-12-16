import YNext.TightFinite

/-! A uniform game restricted to one deadline. The cut itself
may be outside the solved interval when the supplied position is
already within it. All successful plays preserve the deadline. -/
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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}

open YNext.Inside.Inner (Unary Relation)
variable {p₀ q₀ r₀ : B.O}

variable {H : Moment B (m+1)}


theorem Bound.more (q : Bound U V W) (l : W≤H) : Bound U V H := by
  rcases Moment.owner_le l |>.lt_or_eq with t|t
  · exact .inl ((le_of_lt_or_eq (q.imp_right And.left)).trans_lt t)
  rcases q with h|⟨a,g⟩
  · exact .inl (h.trans_eq t)
  refine .inr ⟨a.trans t,?_⟩
  rcases (Moment.band_le l t).lt_or_eq with u|u
  · exact .inl ((le_of_lt_or_eq (g.imp_right And.left)).trans_lt u)
  exact g.imp (fun h => h.trans_eq u) fun k => ⟨k.1.trans u,k.2.trans (Moment.digit_le l t u)⟩

theorem Under.more (a : Under U s) (l : U≤H) : Under H s :=
  ⟨fun _ x => (a.1 _ x).trans_le l,fun h => (a.2 h).more l⟩

def restrictTo (T : Case.Table B) (R : Table B (m+1)) (H : Moment B (m+1)) :
    Table B (m+1) := fun U s => Under H s ∧ respond (game T m) R U s

theorem Wired.restrict (v : Wired R) (T : Case.Table B) (H : Moment B (m+1)) :
    Wired (restrictTo T R H) := by
  obtain ⟨u,q⟩ := v.known
  refine ⟨u,?_⟩
  intro Y Γ h J Θ π p V s t y
  exact (view_Under (Seen.fixed H) (object y)).and
    (view_respond (game T m) (q (p.term h)) t (object y))

theorem CoversClock.call (a : CoversClock T R H) (v : Lawful m s)
    (u : Under U s) (w : Under H s) :
    Call (Until U R) s k g ↔ Call (restrictTo T R H) s k g := by
  refine and_congr_right fun p => ?_
  have y := u.1 _ p.1.cut
  have h := w.1 _ p.1.cut
  rw [Until,restrictTo,a s v _ p.1.cut h g]
  exact ⟨fun f => ⟨f.2.1.more h.le,f.2⟩,fun f => ⟨y,f.2⟩⟩

theorem CoversClock.same (a : CoversClock T R H) (v : Lawful m s)
    (u : Under U s) (w : Under H s) :
    Fails T (Until U R) s ↔ Fails T (restrictTo T R H) s := by
  have step {h : B.O} (A : Table B (m+1)) (b : Fault T A s h) (i : B.N) (p : i≤depth h) :
      SoundAt (Until U R) h i ↔ SoundAt (restrictTo T R H) h i :=
    a.call (b.fits ⟨v,u⟩ i p).1 (b.fits ⟨v,u⟩ i p).2 (b.fits ⟨v,w⟩ i p).2
  apply exists_congr
  intro h
  constructor
  · intro b
    refine ⟨b.1,?_,?_⟩
    · intro i p
      have e := b.2.1 i p
      exact ⟨(step _ b _ (succ_le.mpr p)).mp e.1,e.2⟩
    exact b.2.2.imp_right fun t => ⟨(step _ b _ (zero_bound _ _)).mp t.1,t.2⟩
  intro b
  refine ⟨b.1,?_,?_⟩
  · intro i p
    have e := b.2.1 i p
    exact ⟨(step _ b _ (succ_le.mpr p)).mpr e.1,e.2⟩
  exact b.2.2.imp_right fun t => ⟨(step _ b _ (zero_bound _ _)).mpr t.1,t.2⟩

structure CapGame (T : Case.Table B) (R : Table B (m+1)) (H : Moment B (m+1)) : Prop
    extends Wired R where
  top : H.owner=brim B
  read : ∀ U s, R U s ↔ Under U s ∧ Clear T R s ∧ Under H s

theorem CoversClock.solved (a : CoversClock T R H) (q : Wired R) (e : H.owner=brim B) :
    CapGame T (restrictTo T R H) H := by
  refine ⟨q.restrict ..,e,?_⟩
  intro U s
  constructor
  · rintro ⟨w,u,v,h⟩
    exact ⟨u,⟨v,mt (a.same v u w).mpr h⟩,w⟩
  rintro ⟨u,⟨v,h⟩,w⟩
  exact ⟨w,u,v,mt (a.same v u w).mp h⟩

theorem limited_game (T : Case.Table B) (m : ℕ) (p : 0<m) (h : m-1<n) (t : ℕ) :
    ∃ R, CapGame T R (horizon B m t) := by
  obtain ⟨R,u,b⟩ := compressed T m p h t
  exact ⟨_,b.solved u rfl⟩

#print axioms limited_game
end
end YNext.Inside.Language
