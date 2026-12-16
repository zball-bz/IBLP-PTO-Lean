import KPLevels.Bare
import OneYTruth.Gap.PartialRead

/-! Internal valuation domains are obtained by separation on a
transitive hull and closure under one more graph entry. Only KP
is used. This step does not assume that the universe is L. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse Formula

namespace Core
variable (A : Core V)
include A

theorem advance (s : SafeHull V c) (u : Mem V A.omega c) (v : Mem V f c)
    (k : Val.FunctionTo V a f) (a0 : Mem V a c) (w : Mem V y a) :
    ∃g, Mem V g c ∧ Val.FunctionTo V a g ∧ Val.Append V f y g := by
  obtain ⟨n,e,d,r⟩ := k
  obtain ⟨z,m,h⟩ := s.closed.pair n y (s.1 _ u _ (e _ A.least.1)) (s.1 _ a0 _ w)
  obtain ⟨g,l,t⟩ := s.closed.add _ _ v m
  have entry (i x) : Graph.Entry V g i x ↔ Graph.Entry V f i x ∨ (i=n ∧ x=y) := by
    constructor
    · rintro ⟨j,p,q⟩
      rcases (t _).mp p with k|rfl
      · exact .inl ⟨_,k,q⟩
      exact .inr (q.injective h)
    rintro (⟨j,p,q⟩|⟨rfl,rfl⟩)
    · exact ⟨j,(t _).mpr (.inl p),q⟩
    exact ⟨_,(t _).mpr (.inr rfl),h⟩
  obtain ⟨p,j,b⟩ := A.least.1.2 _ (e _ A.least.1)
  refine ⟨g,l,⟨p,fun _ k => A.least.2 _ k _ j,⟨?_,?_⟩,?_⟩,
    n,e,d,⟨z,(t _).mpr (.inr rfl),h⟩,?_⟩
  · intro x q
    rcases (t _).mp q with q|rfl
    · obtain ⟨i,v,s,r⟩ := d.1 _ q
      exact ⟨i,v,(b _).mpr (.inl s),r⟩
    exact ⟨n,y,(b _).mpr (.inr rfl),h⟩
  · intro i q
    rcases (b _).mp q with q|rfl
    · obtain ⟨x,l,k⟩ := d.2 _ q
      refine ⟨x,(entry _ _).mpr (.inl l),fun _ h => ?_⟩
      rcases (entry _ _).mp h with v|⟨rfl,_⟩
      · exact k _ v
      exact (A.kp.no_self _ q).elim
    refine ⟨y,(entry _ _).mpr (.inr ⟨rfl,rfl⟩),fun x h => ?_⟩
    exact ((entry _ _).mp h).elim (fun v => (A.kp.no_self _ (d.domain v)).elim) And.right
  · intro i x q
    exact ((entry _ _).mp q).elim (r _ _) (fun v => v.2.symm ▸ w)
  exact fun x => (t _).trans (or_congr Iff.rfl
    ⟨by rintro rfl;exact h,fun p => A.same_pair p h⟩)

theorem valuations [Nonempty U] (a : U) : ∃d, Val.Domain V a d := by
  obtain ⟨c,s,u,a0,_,_⟩ := A.ready a a a
  let Q := Val.functionTo 1 0
  let P := fun f => InFrame V c Q (fun i => if i=0 then f else a)
  have e : Def V {id} P := by
    apply check_frame (σ:=fun i f => if i=0 then f else a)
    intro i
    by_cases h : i=0
    · subst i;exact ident
    simp only [if_neg h];exact .const _
  have read {f} (k : Mem V f c) : P f ↔ Val.FunctionTo V a f := by
    let ρ : ℕ → Inside V c := fun i => if i=0 then ⟨f,k⟩ else ⟨a,a0⟩
    have eq : (fun i => (ρ i).val)=(fun i => if i=0 then f else a) := by
      funext i;unfold ρ;split <;> rfl
    unfold P;rw [←eq]
    exact (in_frame _ (Val.functionTo_matrix 1 0) ρ).trans
      ((Val.functionTo_real (σ:=ρ) 1 0).trans ((A.asWindow s u).functionTo (ρ 1) (ρ 0)))
  obtain ⟨d,v⟩ := A.kp.separate c e
  refine ⟨d,(Valuation.complete A).mpr ⟨?_,?_,?_⟩⟩
  · intro f k
    obtain ⟨m,h⟩ := (v _).mp k
    exact (read m).mp h
  · obtain ⟨x,m,h⟩ := A.least.1.1
    have k := s.1 _ u _ m
    have q : Val.FunctionTo V a x := ⟨x,fun _ t => A.least.2 _ t _ m,
      ⟨fun _ p => (h _ p).elim,fun _ p => (h _ p).elim⟩,fun _ _ ⟨_,p,_⟩ => (h _ p).elim⟩
    exact ⟨x,(v x).mpr ⟨k,(read k).mpr q⟩,h⟩
  intro f k y w
  obtain ⟨m,h⟩ := (v _).mp k
  obtain ⟨g,l,t,r⟩ := A.advance s u m ((read m).mp h) a0 w
  exact ⟨g,(v _).mpr ⟨l,(read l).mpr t⟩,r⟩

#print axioms valuations
end Core
end
end GapStudy.Separation
