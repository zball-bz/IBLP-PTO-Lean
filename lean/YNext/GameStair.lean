import YNext.GameFamily
import PanelStair.Reread

/-! To open a closed A stair, lower the entire current owner,
then restart at the old terminal point. Only the first cell
requires an explicit comparison. -/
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

variable {n₀ p₀ q₀ : B.N}


theorem arith_sealedAt {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.sealedAt B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.sealedAt) @Arith.Moves.sealedAt_def h0 h1

theorem arith_promoted {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.promoted B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.promoted) @Arith.Moves.promoted_def h0 h1

theorem arith_ASeat {u0 u1 u2 u3 u4 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) (h4 : Number B Γ u4) :
    Def B.H Γ (fun y => Arith.Moves.ASeat B.A (u0 y) (u1 y) (u2 y) (u3 y) (u4 y)) :=
  predicate5 (F:=Arith.Moves.ASeat) @Arith.Moves.ASeat_def h0 h1 h2 h3 h4

theorem arith_Stair {u0 u1 u2 u3 u4 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) (h4 : Number B Γ u4) :
    Def B.H Γ (fun y => Arith.Moves.Stair B.A (u0 y) (u1 y) (u2 y) (u3 y) (u4 y)) :=
  predicate5 (F:=Arith.Moves.Stair) @Arith.Moves.Stair_def h0 h1 h2 h3 h4

theorem origin_up (q : Origin U) (t : U.owner=δ.val) :
    (rise δ).shiftTime U=crown (m:=m) B 0 0 :=
  Moment.equal (lift_owner t) q.1 (((rise_ready.mpr t.le).origin q).2.1.trans (lift_owner t)) q.2.2

theorem read_stair (b : ASeat B.A (sheet d) i j k r)
    (v : Lawful m d) (h : (stamp m d i).owner=δ.val)
    (c : Cut m d f) (p : sheet f=promoted B.A (sheet d) 1)
    (q : stamp m f (tip B.A (sheet f))=crown B 0 0) :
    Aligned δ m f (laterRow B.A (sheet f) r 0) := by
  have y := b.reading
  have w := y.shifted
  have a := y.start_eq.mpr (pos_one B.A).ne'
  have z : tip B.A (sheet f)=tip B.A (sheet d) := by rw [p,y.facts.tip]
  have l := b.stair.firstEdge.lt.trans (b.stair.less v.stem)
  have e := c.keep _ (c.prune.inside b.stair.firstEdge.left (l.le.trans_eq z.symm))
    (l.trans_eq z.symm)
  refine ⟨by rw [p];exact y.first,?_,?_,?_⟩
  · rw [p,w.beginAt.left];exact a
  · rw [p,w.beginAt.left,e,h]
  intro u v₀ t o
  rw [p] at o
  obtain ⟨rfl,_,o⟩ := w.only y.route.1.stem o
  rw [o,←p,q,e]
  exact (origin_up ((v.node _ b.stair.firstEdge.left).2 (.inr b.startAt)) h).symm

theorem Clear.stair_good (a : Clear T R s) (z : Game T R) (b : ASeat B.A (sheet s) i j k r)
    (t : (stamp m s (tip B.A (sheet s))).owner=brim B) : T.good r := by
  obtain ⟨δ,q,w⟩ := z.lock s
  obtain ⟨d,u,v⟩ := w.lower z a q
  have l := (a.1.owner_on b.stair.firstEdge.left a.1.stem.top
    (a.1.stem.max _ b.stair.firstEdge.left) b.cont).trans t
  have e := u.lower_top b.stair.firstEdge.left l
  have y := u.lower_top a.1.stem.top t
  rw [u.same] at y b
  obtain ⟨f,p,c,h,g⟩ := v.restart z v.1.stem.top (crown_origin B m)
    (by rw [y];exact δ.property.2)
  have p₀ : sheet f=promoted B.A (sheet d) 1 := p
  have x := read_stair b v.1 e c p₀ h
  refine flight_good z w g (k:=k) (by rw [p₀];exact b.flight) x ?_
  rw [c.prune.raw,b.stair.length,nxt,add_comm k 1,add_assoc]

#print axioms Clear.stair_good
end
end YNext.Inside.Language
