import YNext.LongStair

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
variable {A C : Key B} {b : Fin (m+1)} {d₀ : ℕ}

open Arith.Moves.Siblings

open IBLP (Diagram)
open IBLP.Shift (Road)
open IBLP.Shift.Tiles (root2 Mode)
open IBLP.Shift.Tiles.Mode (wide)
open LongTiles (landing portion)
variable {X : Diagram} {α β : ℕ} {χ : List ℕ} {c : Fin (m+1)}


structure Lineage (s : B.O) : Prop where
  root : start B.A (sheet s) 0
  first : edge B.A (sheet s) 0 1
  one : slot B.A (sheet s) 1=1
  openPath : shut B.A (sheet s) 0 (tip B.A (sheet s))


structure Platform (s : B.O) (X : Diagram) (a : ℕ) : Prop extends Lineage s where
  raw_eq : raw B.A (sheet s)=Arith.diagram B.A X
  end_eq : tip B.A (sheet s)=Arith.number B.A a
  red : slot B.A (sheet s) (tip B.A (sheet s))=0
  cold : ¬hot B.A (sheet s) (tip B.A (sheet s))

theorem Lineage.add (p : Lineage s) (v : Lawful m s) (h : Added s d U)
    (e : ¬start B.A (sheet d) (nxt B.A (sheet s))) : Lineage d := by
  have a := h.step
  refine ⟨((a.node v.stem p.first.left).start p.first.left).mp p.root,
    a.keep v.stem p.first,((a.node v.stem p.first.right).slot p.first.right).symm.trans p.one,?_⟩
  rw [a.endAt]
  exact (a.early.shut (v.stem.below v.stem.top) p.openPath).join
    (shut.single h.legal.stem a.last e)


theorem blank_clear (z : Game T R) : ∃ s, sheet s=blank B.A 1 ∧ Clear T R s ∧
    stamp m s 0=crown B 0 0 := by
  have w := blank_live B.A 1
  obtain ⟨u,y,p,q,r⟩ := blank_read B.A 1
  have h : CanStamp (blank B.A 1) (fun _ => crown (m:=m) B 0 0) :=
    canStamp_of (fun _ _ _ _ => Seen.fixed _)
  obtain ⟨s,f,e,a₀⟩ := h.make w.1.stem
  have a := a₀ 0 r.marked
  have v : Lawful m s := by
    refine ⟨f,by rw [e];exact w,by rw [e];exact u,?_,?_,?_⟩
    · intro i n
      rw [listed,e] at n
      rw [PointOK,e,(q _).mp n,a]
      exact ⟨.inl ⟨rfl,r.slot⟩,fun _ => crown_origin ..,Allows.high_at _⟩
    · intro i j x
      rw [e] at x
      exact (x.lt.ne (((q _).mp x.left).trans ((q _).mp x.right).symm)).elim
    intro i n z
    rw [listed,e] at n
    rw [e,(q _).mp n] at z
    exact (r.hot.mp z rfl).elim
  have g : Good T s := by rw [Good,e,y];exact T.empty
  have t : Internal (fun d => d=s) := by
    apply z.internal
    intro Y Γ x l b
    vector_form
  refine ⟨s,e,clear_of t rfl v (fun _ w => w.symm ▸ g) ?_,a⟩
  rintro _ rfl k d c
  have x := c.1.1
  rw [e] at x
  exact (no_cut B.A 1 k x).elim

theorem first_one (z : Game T R) :
    ∃ d, sheet d=paired B.A (blank B.A 1) ∧ Clear T R d ∧ Lineage d ∧
      stamp m d 0=crown B 0 0 := by
  obtain ⟨s,e,h,y⟩ := blank_clear z
  obtain ⟨_,u,p,_,q⟩ := blank_read B.A 1
  have v : PairRow B.A (sheet s) := by rw [e];exact empty_pair B.A 1
  have n : nxt B.A (sheet s)=1 := by rw [e,nxt,u,empty_len,zero_add]
  have r : tip B.A (sheet s)=0 := by rw [e,p]
  obtain ⟨d,a,x,t⟩ := h.add_two z v (U:=crown B 0 1)
    (by rw [r,y];exact crown_next ..) rfl
  have w := added v.live (twoRow B.A (sheet s)) 1 0 0 0
  have f : edge B.A (sheet d) 0 1 := by rw [←n,←r];exact x.step.last
  have m₀ := h.1.stem.root
  refine ⟨d,by rw [a,e],t,⟨?_,f,?_,?_⟩,(x.keep _ m₀).trans y⟩
  · apply ((x.step.node h.1.stem m₀).start m₀).mp
    rw [e];exact q.start.mpr (pos_one B.A).ne'
  · rw [←n,a,paired,w.slot,n]
  rw [x.step.endAt,n]
  exact shut.single t.1.stem f (by rw [←n,a];exact fun g => w.start.mp g rfl)


theorem first_platform (z : Game T R) (l : (0:Fin (m+1))<b) :
    ∃ d, Clear T R d ∧ Platform d root2 2 ∧ stamp m d (tip B.A (sheet d))=crown B b 0 := by
  obtain ⟨s,e,h,u,y⟩ := first_one z
  have t : Triple B.A (sheet s) 0 := by rw [e];exact Arith.Moves.first_three B.A 1
  have pos : 1≤dim B := Nat.succ_le_succ (Nat.zero_le _)
  have price : Reserve (high B) (0+1) := (Reserve.full B).restrict pos
  obtain ⟨d,g,w,p⟩ := h.add_cluster z (show Plant 0 B.A (sheet s) 0 from ⟨t,t.reach⟩)
    (fun _ => u.root) (fun v => (Nat.lt_irrefl _ v).elim) y price (crown_later l)
  have c := Siblings.written t.live 0 0
  refine ⟨d,p,⟨u.add h.1 w (by rw [g];exact fun r => c.start.mp r rfl),?_,?_,?_,?_⟩,w.tip⟩
  · rw [g,c.rows,Siblings.rows]
    obtain ⟨_,a,x,_,_⟩ := blank_read B.A 1
    have z₀ := added (blank_live B.A 1) (twoRow B.A (blank B.A 1)) 1 0 0 0
    have r : nxt B.A (blank B.A 1)=1 := by rw [nxt,a,empty_len,zero_add]
    have m : raw B.A (sheet s)=append B.A (Arith.EmptyCode B.A) (two B.A 0 1) := by
      rw [e,paired,z₀.rows,twoRow,r,x,a]
    have f : tip B.A (sheet s)=1 := by rw [e,paired,z₀.endAt,r]
    rw [threeRow,nxt,m,f,append_size,empty_len,zero_add]
    exact Tables.initial_code B.A
  · rw [g,c.endAt,e,paired,nxt,(added (blank_live B.A 1) _ _ _ _ _).rows,
      append_size,(blank_read ..).2.1,empty_len,zero_add,add_one]
    rfl
  · rw [g,c.endAt];exact c.slot
  rw [g];exact added_cold t _

#print axioms first_platform
end
end YNext.Inside.Language.Multi
