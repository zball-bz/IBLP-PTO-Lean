import YNext.LimitedPair

/-! The supplier on the previous block preserves the exact
numerical flags of a long row, at either type of band. -/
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


theorem Clear.vertical_under (w : Clear T R s) (z : CapGame T R H) (within : Under H s)
    (p : edge B.A (sheet s) i (tip B.A (sheet s))) (u : start B.A (sheet s) i)
    (l : (stamp m s i).owner=brim B) (v : j≠0) : ∃ d, Return T R s i j d := by
  obtain ⟨δ,n,x⟩ := z.lock s
  obtain ⟨d,h,t⟩ := z.lower x w within n
  have b := w.1.advance p
  have q : (stamp m s (tip B.A (sheet s))).owner=brim B :=
    le_antisymm (Canonical.le_height B.H _) (l.symm.trans_le (Moment.owner_le b.le))
  have y := h.lower_top p.right q
  have y₀ : (stamp m d (tip B.A (sheet d))).owner<(stamp m s i).owner := by
    rw [←h.same,y,l];exact δ.property.2
  obtain ⟨f,e,c,a,g⟩ := t.reset_under z t.1.stem.top ((w.1.node _ p.left).2 (.inr u)) y₀ v
  have s₀ := (trim_correct t.1.stem t.1.stem.top 0 j 0 0).tip
  have g₀ : tip B.A (sheet f)=tip B.A (sheet s) := by rw [e,s₀,h.same]
  refine ⟨f,by rw [e,h.same],g,by rw [←g₀,a],?_⟩
  intro r m₀ l₀
  have d₀ := (w.1.before_start p.left u m₀ l₀).trans_eq l
  have v' : listed d r := by rw [←h.domain];exact m₀
  have o := l₀.trans p.lt
  rw [c.keep _ (c.prune.inside v' (o.le.trans_eq g₀.symm)) (o.trans_eq g₀.symm),
    h.fixed_small m₀ d₀]

theorem Clear.long_under (w : Clear T R s) (z : CapGame T R H) (within : Under H s)
    (p : edge B.A (sheet s) i (tip B.A (sheet s))) (c : slot B.A (sheet s) (tip B.A (sheet s))=1)
    (d : ¬hot B.A (sheet s) (tip B.A (sheet s))) (o : i=0 → start B.A (sheet s) i)
    (u : j≠0 ↔ start B.A (sheet s) i)
    (e : stamp m s i=crown B b 0) : ∃ f, Return T R s i j f := by
  by_cases t : start B.A (sheet s) i
  · exact w.vertical_under z within p t (by rw [e];rfl) (u.mpr t)
  have a : j=0 := of_not_not (mt u.mp t)
  have v : 0< i := lt_of_le_of_ne (zero_bound B.A i) fun h => t (o h.symm)
  rw [a]
  exact LastPair.horizontal_under ⟨p,c,d,v,t⟩ w z within e



theorem Added.limited_receive (v : Added s d U) (a : Clear T R s) (z : CapGame T R H)
    (c : Call R d k g) : ∃ f, Got T R s k g f := by
  obtain ⟨⟨h,w,b⟩,u⟩ := c
  have p := v.step
  have y := p.limit a.1.stem h.cut
  have g₀ := z.clear u
  rcases y.eq_or_lt with l|l
  · refine ⟨g,p.prior h a.1.live v.legal.route g₀.1.live l.le
      (fun e => (e.ne l).elim) (fun _ => w),fun _ _ => Identical.refl ..,
      fun _ _ _ => rfl,?_,g₀,fun e => (e.ne l).elim⟩
    exact fun i n => (b i (p.inOld a.1.stem n)
      ((a.1.stem.below n).trans_eq l.symm)).trans (v.keep _ n)
  obtain ⟨q,t⟩ := p.query a.1.route h w l
  have x : Call R s k g :=
    z.again ⟨q,t,fun _ n e => (b _ (p.inOld a.1.stem n) e).trans (v.keep _ n)⟩ a.1 u
  obtain ⟨f,r,d₀⟩ := a.play x
  exact ⟨f,p.prior h a.1.live v.legal.route r.legal.live l.le (fun _ => r.reply)
    (fun e => (l.ne e).elim),r.step.low,r.low,r.old,d₀,fun _ => r⟩


#print axioms Clear.long_under
#print axioms Added.limited_receive
end
end YNext.Inside.Language
