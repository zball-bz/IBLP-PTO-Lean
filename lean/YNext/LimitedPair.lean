import YNext.LimitedReflect

/-! Horizontal transfer with a restricted deadline. The larger
pair is assumed to fit. This is exactly the case needed in every
long row, all of which precede the finite terminal band. -/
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

variable {H : Moment B (m+1)}

namespace Dropped
variable (b : Dropped m s d i)
include b
theorem limited_supply (allowed : Under H s) (a : Lawful m s) (z : CapGame T R H) (p : Call R d k g)
    (v : P B.A k=tip B.A (sheet s)) :
    ∃ h, Call R s k h ∧ sheet h=sheet g ∧ EarlierPair m g h (φ B.A k i) := by
  obtain ⟨q₀,e,u⟩ := b.at_end p.1 v
  have y := z.clear p.2
  obtain ⟨h,t,c,w,r⟩ := y.raise_digit z u (by rw [e];exact b.last.zero b.lawful)
    (U:=stamp m s i) (by rw [e];exact b.lower) (b.pair.zero a)
  have d₀ : tip B.A (sheet h)=φ B.A k i := by rw [t,q₀]
  have f : EarlierPair m g h (φ B.A k i) := by
    intro j l e
    exact c.keep _ (by unfold listed;rw [t];exact l) (e.trans_eq d₀.symm)
  refine ⟨h,z.call ?_ a r (by rw [v];exact (allowed.limit a).le),t,f⟩
  have m₀ := p.1
  rw [Offer,b.same] at m₀
  refine ⟨m₀.1,by rw [t];exact m₀.2.1,?_⟩
  intro j n l
  have e := a.stem.tight _ _ _ b.pair.adj n (l.trans_eq v)
  rcases e.eq_or_lt with e|e
  · subst j;rw [←d₀];exact w
  have u := (m₀.2.1.low.point _ n l).marked
  have n' : listed d j := by unfold listed;rw [b.same];exact n
  rw [f _ u (m₀.1.strict n b.pair.adj.left e),p.1.2.2 _ n' l,b.keep _ n e]


theorem limited_call (allowed : Under H s) (a : Lawful m s) (z : CapGame T R H) (p : Call R d k g) :
    ∃ h, Call R s k h ∧ sheet h=sheet g ∧ EarlierPair m g h (φ B.A k i) := by
  rcases le_or_gt (P B.A k) i with l|l
  · exact ⟨g,z.again (b.earlier_offer p.1 l) a p.2,rfl,fun _ _ _ => rfl⟩
  have q := p.1.1.cut
  rw [b.same] at q
  exact b.limited_supply allowed a z p ((b.pair.tail a q l.le).resolve_left l.ne')

theorem limited (a : Clear T R s) (y : CapGame T R H) (h : Under H s) : Clear T R d := by
  refine clear_reflect (M:=fun d s => Under H s ∧ ∃ i, Dropped m s d i) ?_ ⟨h,_,b⟩ a b.lawful ?_ ?_
  · apply y.internal
    intro Y Γ u h v
    game_form
  · rintro d s ⟨_,i,e⟩
    rw [e.same]
  rintro d s ⟨w,i,b⟩ u k g c
  obtain ⟨h,e,x,v⟩ := b.limited_call w u.1 y c
  obtain ⟨f,t,z⟩ := u.play e
  obtain ⟨l,q,p⟩ := b.update t u.1 c.1 (y.fits c.2).1 x v
  exact ⟨l,f,q,⟨t.deadline u.1 w,_,p⟩,z⟩

end Dropped

variable {b : Fin (m+1)}
theorem LastPair.compress_under (p : LastPair s i) (a : Clear T R s) (z : CapGame T R H) (w : Under H s)
    (e : stamp m s i=crown B b 0) (v : Available (rise δ).rev m s) :
    ∃ d, Dropped m s d i ∧ Clear T R d ∧ stamp m d i=mobile δ b 0 ∧
      stamp m d (tip B.A (sheet s))=mobile δ b 1 := by
  obtain ⟨d,u,h,l⟩ := reshape_pair a.1 p (by rw [e];exact mobile_less δ b 0 0)
    (p.space a.1 e v) (mobile_next δ b) rfl rfl
  exact ⟨d,u,u.limited a z w,h,l⟩


theorem LastPair.horizontal_under (p : LastPair s i) (a : Clear T R s) (z : CapGame T R H) (w : Under H s)
    (e : stamp m s i=crown B b 0) : ∃ d, Return T R s i 0 d := by
  obtain ⟨δ,u,r⟩ := z.lock s
  obtain ⟨d,v,y,_,l⟩ := p.compress_under a z w e ((framed_low r.rich a.1).mp u)
  have h : stamp m d (tip B.A (sheet d))=mobile δ b 1 := by rw [v.same,l]
  obtain ⟨f,g,c,t,w⟩ := y.switch_slot z y.1.stem.top (by rw [h];rfl)
    (U:=crown B b 0) (by rw [h];exact mobile_less δ b 1 0) rfl
  have s₀ := (trim_correct y.1.stem y.1.stem.top 0 0 0 0).tip
  have h₀ : tip B.A (sheet f)=tip B.A (sheet s) := by rw [g,s₀,v.same]
  refine ⟨f,by rw [g,v.same],w,by rw [←h₀,t,e],?_⟩
  intro j n p₀
  have k : listed d j := by rw [listed,v.same];exact n
  have q := p₀.trans p.adj.lt
  have u' := c.prune.inside k (q.le.trans_eq h₀.symm)
  rw [c.keep j u' (q.trans_eq h₀.symm),v.keep j n p₀]


#print axioms LastPair.horizontal_under
end
end YNext.Inside.Language
