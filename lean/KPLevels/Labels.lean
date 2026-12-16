import KPLevels.Pool

/-! Generation uses ordinals as letters. Closing under adjunction
suffices for pairs, arbitrary internally parsed formula codes and
every internally finite parameter list from generated letters. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g i j k l m n o p q r s t u v w x y z η : U}
open Parse

def Generated {R : Resource V c g} (D : Depth R) (d : U) :=
  ∀x, Mem V x d ↔ Available V c D.all x

namespace Generated
variable {R : Resource V c g} {D : Depth R} (h : Generated D d)
include h

theorem sub : Sub V d c := by
  intro x m
  obtain ⟨_,_,r⟩ := (h _).mp m
  exact r.1

variable [Nonempty U]

theorem letter (l : Mem V x c) (o : Head.Ord V x) : Mem V x d := (h _).mpr (D.available l o)

theorem number (l : Mem V x R.H.omega) : Mem V x d :=
  h.letter (R.safe.1 _ R.omega _ l) (PairLex.member_ord R.H.ord l)

theorem zero (p : Zero V z) : Mem V z d := by
  obtain ⟨x,l,q⟩ := R.H.least.1.1
  exact R.H.kp.zero_eq q p ▸ h.number l

theorem join (u : Mem V x d) (v : Mem V y d) (e : Adjoins V x y z) : Mem V z d := by
  obtain ⟨b,b0,q⟩ := R.safe.closed.add _ _ (h.sub _ u) (h.sub _ v)
  have w := R.H.ext b z fun t => (q t).trans (e t).symm
  obtain ⟨a,m,f⟩ := R.H.least.1.1
  obtain ⟨j,n,k⟩ := R.H.least.1.2 _ m
  exact (h _).mpr (D.call ((h _).mp (h.number n)) ((h _).mp u)
    ((h _).mp v) (w ▸ b0) (.inr ⟨a,(k _).mpr (.inr rfl),k,.inl ⟨f,e⟩⟩))

theorem doubled (u : Mem V x d) (v : Mem V y d) (e : KDouble V z x y) : Mem V z d := by
  obtain ⟨a,m,n⟩ := R.H.least.1.1
  obtain ⟨s,l⟩ := R.H.kp.facts.double x x
  have j : Adjoins V a x s := fun t => (l t).trans
    (or_self_iff.trans (or_iff_right (n t)).symm)
  exact h.join (h.join (h.number m) u j) v fun t =>
    (e t).trans (or_congr ((l t).trans or_self_iff).symm Iff.rfl)

theorem pair (u : Mem V x d) (v : Mem V y d) (e : Graph.Pair V z x y) : Mem V z d := by
  obtain ⟨s,b,l,r,p⟩ := e
  exact h.doubled (h.doubled u u l) (h.doubled u v r) p

theorem node {j : ℕ} (u : Mem V n R.H.omega) (v : Mem V p d) (e : Node V f n j p) :
    Mem V f d := by
  obtain ⟨b,s,l,r,a⟩ := e
  exact h.pair (h.number u) (h.pair (h.number (R.H.tag _ a)) v r) l

theorem formula (q : Well V f n) : Mem V f d := by
  obtain ⟨_,z,m,k⟩ := q
  have a : Def V {id} (fun x => Mem V x z → Mem V x d) := by kp_form
  refine R.H.descend a ?_ f m
  intro x four six i
  obtain ⟨l,p,o,r⟩ := k _ i
  have t := o _ R.H.least.1
  rcases r with ⟨e,x,y,b,lx,ly⟩|⟨e,j,_⟩|⟨e,x,y,b,⟨lx,_⟩,ly,_⟩|⟨e,_,_,j,_⟩
  · have u := R.H.ord.1 _ t
    have v := h.pair (h.number (u _ lx)) (h.number (u _ ly)) b
    exact e.elim (h.node t v) (h.node t v)
  · exact h.node t (four _ (e.down (i:=0) rfl) j) e
  · have l := six _ (e.down (i:=2) (Parse.Descent.below (k:=0) b (.inl rfl) rfl)) lx
    have r := six _ (e.down (i:=2) (Parse.Descent.below (k:=0) b (.inr rfl) rfl)) ly
    exact h.node t (h.pair l r b) e
  exact h.node t (four _ (e.down (i:=0) rfl) j) e

#print axioms formula
end Generated
end
end GapStudy.Separation
