import YNext.GamePlatform

/-! Initialization at the empty table and the two literal rows. -/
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

variable {b : Fin (m+1)}

open YNext.Inside.Tables (level landing betweenPts)
variable {c : Fin (m+1)} {a : ℕ}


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
      exact ⟨.inl ⟨rfl,r.slot⟩,fun _ => crown_origin ..⟩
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
    inside_form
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

theorem first_platform (z : Game T R) (l : NextBand 0 b) :
    ∃ d, Clear T R d ∧ Platform d 0 ∧ stamp m d (tip B.A (sheet d))=crown B b 0 := by
  obtain ⟨s,e,h,u,y⟩ := first_one z
  have t : Triple B.A (sheet s) 0 := by rw [e];exact Arith.Moves.first_three B.A 1
  obtain ⟨d,g,w,p⟩ := h.add_long z t (fun _ => u.root) y l
  refine ⟨d,p,long_platform u h.1 w g ?_,w.tip⟩
  obtain ⟨_,a,x,_,_⟩ := blank_read B.A 1
  have z₀ := added (blank_live B.A 1) (twoRow B.A (blank B.A 1)) 1 0 0 0
  have r : nxt B.A (blank B.A 1)=1 := by rw [nxt,a,empty_len,zero_add]
  have m : raw B.A (sheet s)=append B.A (Arith.EmptyCode B.A) (two B.A 0 1) := by
    rw [e,paired,z₀.rows,twoRow,r,x,a]
  have f : tip B.A (sheet s)=1 := by rw [e,paired,z₀.endAt,r]
  rw [pile,threeRow,nxt,m,f,append_size,empty_len,zero_add]
  exact Tables.initial_code B.A

#print axioms blank_clear
#print axioms first_platform
end
end YNext.Inside.Language
