import YNext.MultiNative
import PanelStair.Reread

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
open Hull (Core Low Rich)
variable {δ : Hull.Gate B} {n₀ p₀ q₀ : B.N}


omit [Dimension B] in
section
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

end

theorem origin_up (q : Origin U) (t : U.owner=δ.val) :
    (rise δ).shiftTime U=crown (m:=m) B 0 0 :=
  Moment.equal (lift_owner t) q.1 q.2.1 q.2.2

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
  exact (origin_up (v.begins b.stair.firstEdge.left (.inr b.startAt)) h).symm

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

variable {b : Fin (m+1)}

theorem add_stair (a : Lawful m s) (u : ASeat B.A (sheet s) i j k r)
    (x : stamp m s (tip B.A (sheet s))=crown B b 0) :
    ∃ d, sheet d=sealedAt B.A (sheet s) r ∧ Added s d (crown B b 1) := by
  have t := u.stair.written
  refine a.silent (u.stair.silent u.live u.cold) (.inr ⟨rfl,?_⟩)
    (fun h => t.start.mp h rfl) (by rw [x];exact crown_next ..)
    (Allows.high_at _) (fun h => (u.cold h).elim)
  rw [t.slot,u.last,zero_add]

theorem stair_clear (z : Game T R) (a : Clear T R s) (u : ASeat B.A (sheet s) i j k r)
    (x : stamp m s (tip B.A (sheet s))=crown B b 0)
    (q : sheet d=sealedAt B.A (sheet s) r) (v : Added s d (crown B b 1)) :
    Clear T R d := by
  let X := fun d => ∃ s i j k r, Clear T R s ∧ ASeat B.A (sheet s) i j k r ∧
    stamp m s (tip B.A (sheet s))=crown B b 0 ∧ sheet d=sealedAt B.A (sheet s) r ∧
    Added s d (crown B b 1)
  have y : Internal X := by
    apply z.internal
    intro Y Γ u h p
    unfold X
    vector_game
  refine clear_of y ⟨s,i,j,k,r,a,u,x,q,v⟩ v.legal ?_ ?_
  · rintro d ⟨s,i,j,k,r,a,u,x,q,_⟩
    rw [Good,q,u.stair.written.rows]
    exact a.stair_good z u (by rw [x];rfl)
  rintro d ⟨s,i,j,k,r,a,u,x,q,v⟩ h g c
  obtain ⟨f,e⟩ := v.receive a z c
  have n := c.1.1
  have m₀ := c.1.2.1
  rw [q] at n m₀
  have t := u.stair.survey n e.receipt u.one u.cold (e.blue a.1)
  have p := u.receive t
  have w := (e.ends u.cold).trans x
  obtain ⟨l,r₀,o⟩ := add_stair e.result.1 p w
  have d₀ : ¬hot B.A (sheet d) (nxt B.A (sheet s)) := by
    rw [q];exact (u.stair.silent u.live u.cold).idle
  refine ⟨l,e.silent v o d₀ ?_,f,_,_,_,_,e.result,p,w,r₀,o⟩
  rw [q,r₀];exact t.step n m₀ e.low

theorem Clear.add_stair (a : Clear T R s) (z : Game T R) (u : ASeat B.A (sheet s) i j k r)
    (x : stamp m s (tip B.A (sheet s))=crown B b 0) :
    ∃ d, sheet d=sealedAt B.A (sheet s) r ∧ Added s d (crown B b 1) ∧ Clear T R d := by
  obtain ⟨d,y,v⟩ := Multi.add_stair a.1 u x
  exact ⟨d,y,v,stair_clear z a u x y v⟩

#print axioms Clear.add_stair
end
end YNext.Inside.Language.Multi
