import YNext.LimitedSeal

/-! The same two-row initialization works with any admitted
first-band digit, including zero at the highest active band. -/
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

variable {H : Moment B (m+1)}

open YNext.Inside.Tables (level landing betweenPts)
variable {a : ℕ}

theorem blank_under (z : CapGame T R H) : ∃ s, sheet s=blank B.A 1 ∧ Clear T R s ∧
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

theorem first_under (z : CapGame T R H) (bound : crown (m:=m) B 0 1≤H) :
    ∃ d, sheet d=paired B.A (blank B.A 1) ∧ Clear T R d ∧ Lineage d ∧
      stamp m d 0=crown B 0 0 := by
  obtain ⟨s,e,h,y⟩ := blank_under z
  obtain ⟨_,u,p,_,q⟩ := blank_read B.A 1
  have v : PairRow B.A (sheet s) := by rw [e];exact empty_pair B.A 1
  have n : nxt B.A (sheet s)=1 := by rw [e,nxt,u,empty_len,zero_add]
  have r : tip B.A (sheet s)=0 := by rw [e,p]
  obtain ⟨d,a,x,t⟩ := h.two_under z v (U:=crown B 0 1)
    (by rw [r,y];exact crown_next ..) rfl bound
  have w := added v.live (twoRow B.A (sheet s)) 1 0 0 0
  have f : edge B.A (sheet d) 0 1 := by rw [←n,←r];exact x.step.last
  have m₀ := h.1.stem.root
  refine ⟨d,by rw [a,e],t,⟨?_,f,?_,?_⟩,(x.keep _ m₀).trans y⟩
  · apply ((x.step.node h.1.stem m₀).start m₀).mp
    rw [e];exact q.start.mpr (pos_one B.A).ne'
  · rw [←n,a,paired,w.slot,n]
  rw [x.step.endAt,n]
  exact shut.single t.1.stem f (by rw [←n,a];exact fun g => w.start.mp g rfl)


theorem first_at (z : CapGame T R H) (bound : U≤H) (l : Adj (crown B 0 1) U) :
    ∃ d, Clear T R d ∧ Platform d 0 ∧ stamp m d (tip B.A (sheet d))=U := by
  obtain ⟨s,e,h,u,y⟩ := first_under z (l.incr.le.trans bound)
  have t : Triple B.A (sheet s) 0 := by rw [e];exact Arith.Moves.first_three B.A 1
  obtain ⟨d,g,w,p⟩ := h.enter_band z bound t (fun _ => u.root) y l
  refine ⟨d,p,long_platform u h.1 w g ?_,w.tip⟩
  obtain ⟨_,a,x,_,_⟩ := blank_read B.A 1
  have z₀ := added (blank_live B.A 1) (twoRow B.A (blank B.A 1)) 1 0 0 0
  have r : nxt B.A (blank B.A 1)=1 := by rw [nxt,a,empty_len,zero_add]
  have m : raw B.A (sheet s)=append B.A (Arith.EmptyCode B.A) (two B.A 0 1) := by
    rw [e,paired,z₀.rows,twoRow,r,x,a]
  have f : tip B.A (sheet s)=1 := by rw [e,paired,z₀.endAt,r]
  rw [pile,threeRow,nxt,m,f,append_size,empty_len,zero_add]
  exact Tables.initial_code B.A



theorem Platform.next_at (u : Platform s a) (v : Clear T R s) (z : CapGame T R H)
    (h : stamp m s (tip B.A (sheet s))=crown B b 0) (bound : U≤H) (p : Adj (crown B b 1) U) :
    ∃ f, Clear T R f ∧ Platform f (a+1) ∧ stamp m f (tip B.A (sheet f))=U := by
  have x := u.seat v.1
  obtain ⟨d,l,q,w⟩ := v.seal_at z rfl (crown_next B b) rfl (p.incr.le.trans bound) x h
  have e := u.join_three v.1 l
  have r := u.toLineage.add v.1 q (by rw [l];exact fun g => x.stair.written.start.mp g rfl)
  have y : 0<tip B.A (sheet s) := u.first.lt.trans_le (v.1.stem.max _ u.first.right)
  obtain ⟨f,g,t,o⟩ := w.enter_band z bound e (fun c => (y.ne' c).elim)
    ((q.keep _ v.1.stem.top).trans h) p
  exact ⟨f,o,long_platform r w.1 t g (u.join_table v.1 l),t.tip⟩



theorem CapGame.mark (z : CapGame T R H) (a : ℕ) (w : U.band.val=a+1)
    (t : U.owner=brim B) (u : U.slot=0) (h : U≤H) :
    ∃ s, Clear T R s ∧ Platform s a ∧ stamp m s (tip B.A (sheet s))=U := by
  induction a generalizing U with
  | zero =>
    have q : NextBand 0 U.band := w.symm
    exact first_at z h ⟨t.symm,.inr ⟨rfl,q,u⟩⟩
  | succ a ih =>
    let b : Fin (m+1) := ⟨a+1,by omega⟩
    have e : NextBand b U.band := w.symm
    have p : Adj (crown B b 1) U := ⟨t.symm,.inr ⟨rfl,e,u⟩⟩
    have q := (crown_next B b).incr.le.trans (p.incr.le.trans h)
    obtain ⟨s,v,a₀,x⟩ := ih rfl rfl rfl q
    exact a₀.next_at v z x h p

theorem fixed_level (T : Case.Table B) (a : ℕ) (h : a<n) :
    T.good (Arith.diagram B.A (level a)) := by
  obtain ⟨R,z⟩ := limited_game T (a+1) (by omega) (by omega) 0
  have l : lastPlace B (a+1) 0 0≤horizon B (a+1) 0 :=
    (same_tail B (a+1) (0+1) (by decide : (0:Fin 3)<2)).le
  obtain ⟨s,v,a₀,_⟩ := z.mark a rfl rfl rfl l
  rw [←a₀.raw_eq];exact v.good

#print axioms CapGame.mark
#print axioms fixed_level
end
end YNext.Inside.Language
