import YNext.LimitedRequests

/-! At the top end of the exchange only histories fitting the
available final band are admitted. The lower end has smaller
owner, so it automatically fits the top deadline. -/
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


namespace CapGame
variable (a : CapGame T R H) (x : Locked T R δ)
  (ih : ∀ V, V<U → VerticalBelow R H δ V) (bound : U.owner≤δ.val)
include a ih bound

theorem rising (p : Fits U s) (q : Linked (rise δ) m s d) (v : Under H d)
    (c : Call R s k g) :
    ∃ h, Linked (rise δ) m g h ∧ Call R d k h := by
  have u := p.2.1 _ c.1.1.cut
  have y := (Moment.owner_le u.le).trans bound
  have t := a.fits c.2
  obtain ⟨h,w⟩ := Under.present t y
  have r := q.offer w c.1
  have l := v.1 _ r.1.cut
  rw [q.tags _ c.1.1.cut] at l
  refine ⟨h,w,r,?_⟩
  rw [q.tags _ c.1.1.cut]
  exact (ih _ u y _ _ w).mpr ⟨c.2,(w.under t.1 (rise_ready.mpr y) t.2).more l.le⟩

theorem descend (q : Linked (rise δ) m s d) (t : R ((rise δ).shiftTime U) d) : R U s := by
  let V := (rise δ).shiftTime U
  have f := a.fits t
  have y := rise_ready.mpr bound
  have p : Fits U s :=
    ⟨q.rev.lawful f.1,by simpa only [y.back] using q.rev.under f.1 y.next f.2⟩
  have b : U<H := Moment.early_owner ((bound.trans_lt δ.property.2).trans_eq a.top.symm)
  let X := fun s => Fits U s ∧ ∃ d, Linked (rise δ) m s d ∧ Claim R V d
  have h : Internal X := by
    apply a.internal
    intro Y Γ v p l;unfold X;game_form
  apply a.apply_at _ p.2 b.le
  refine clear_of h ⟨p,_,q,t⟩ p.1 ?_ ?_
  · rintro s ⟨_,d,c,r⟩
    rw [Good,←c.same];exact (a.clear r).good
  rintro s ⟨p,d,q,g⟩ k l c
  obtain ⟨e,u,n⟩ := a.rising ih bound p q (a.within g) c
  obtain ⟨l₀,m₀,r⟩ := a.step g n
  obtain ⟨f,w,p₀⟩ := q.rev.transfer u.rev m₀
  exact ⟨f,w,⟨w.legal,w.deadline p.1 p.2⟩,l₀,p₀.rev,r⟩

include x

theorem falling (p : R U s) (q : Linked (rise δ) m s d) (c : Call R d k h)
    (l : Low δ h) : ∃ g, Linked (rise δ) m g h ∧ Call R s k g := by
  obtain ⟨g,w⟩ := low_present x.rich.toCore (a.fits c.2).1 l
  have b := q.rev.offer w.rev c.1
  have u := (a.fits p).2.1 _ b.1.cut
  have y := (Moment.owner_le u.le).trans bound
  refine ⟨g,w,b,((ih _ u y _ _ w).mp ?_).1⟩
  rw [←q.tags _ b.1.cut];exact c.2

theorem ascend (q : Linked (rise δ) m s d) (p : R U s) (v : Under H d) :
    R ((rise δ).shiftTime U) d := by
  have w := a.fits p
  refine (a.read _ _).mpr ⟨q.under w.1 (rise_ready.mpr bound) w.2,
    ⟨q.lawful w.1,?_⟩,v⟩
  intro failed
  obtain ⟨h,l,u⟩ := x.fails d (q.low x.rich w.1) failed
  let X := fun d => ∃ s, Linked (rise δ) m s d ∧ Claim R U s
  have f : Internal X := by
    apply a.internal
    intro Y Γ u h e;unfold X;game_form
  refine u.impossible f ⟨_,q,p⟩ ?_ ?_
  · rintro ⟨s,t,r⟩
    rw [Good,t.same];exact (a.clear r).good
  rintro i _ ⟨s,t,r⟩ c
  obtain ⟨g,v,z⟩ := a.falling x ih bound r t c (ClosedRead.ask_low x.rich.toCore l i)
  obtain ⟨f,b,y⟩ := a.step r z
  obtain ⟨d,e,j⟩ := t.transfer v b
  exact ⟨d,e,f,j,y⟩

omit ih bound in
theorem vertical (U : Moment B (m+1)) : VerticalBelow R H δ U := by
  refine a.earlier (P:=VerticalBelow R H δ) (fun _ h p => view_VerticalBelow p δ (Seen.fixed H) h) ?_ U
  intro U ih b s d h
  exact ⟨fun p => ⟨a.descend ih b h p,a.within p⟩,fun p => a.ascend x ih b h p.1 p.2⟩

end CapGame
#print axioms CapGame.vertical
end
end YNext.Inside.Language
