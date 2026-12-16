import KPLevels.TreeTable

/-! Restrict the alphabet to ordinals strictly below the requested
height. Formula codes and list entries need not come with a priori
ordinal labels. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def RangeOf (V : Relation U) (a c h d : U) :=
  ∀x, Mem V x d ↔ Mem V x c ∧ ∃i, Mem V i a ∧ Graph.Entry V h i x

theorem KP.range_of [Nonempty U] (M : KP V) (a c h : U) : ∃d, RangeOf V a c h d :=
  M.separate c (P:=fun x => ∃ i, Mem V i a ∧ Graph.Entry V h i x) (by kp_form)

structure Letters (R : Resource V c g) (a d : U) : Prop where
  sub : Sub V d c
  num : Sub V R.H.omega d
  ord : Sub V a d
  call : ∀ ⦃r x y z⦄, Mem V r d → Mem V x d → Mem V y d → Mem V z c →
    Call V c g r x y z → Mem V z d

variable {T : Packing V a}
structure Alphabet (F : Tape V c) (a d : U) : Prop where
  sub : Sub V d c
  ord : Sub V a d
  call : ∀ ⦃r x y z⦄, Mem V r d → Mem V x d → Mem V y d → Mem V z c →
    F.run r x y z → Mem V z d

theorem TreeTable.alphabet {F : Tape V c} (p : TreeTable T F h) (M : KP V)
    (v : Sub V a c) (l : RangeOf V a c h d) : Alphabet F a d := by
  have ord : Sub V a d := by
    intro x m
    obtain ⟨i,e⟩ := T.digit M T.left m
    exact (l x).mpr ⟨v _ m,i,e.2.2.1,p.full _ e.2.2.1 _ (v _ m) (.inl e)⟩
  refine ⟨fun _ t => ((l _).mp t).1,ord,?_⟩
  intro r x y z n t w m f
  obtain ⟨r0,i,i0,r1⟩ := (l _).mp n
  obtain ⟨x0,j,j0,x1⟩ := (l _).mp t
  obtain ⟨y0,k,k0,y1⟩ := (l _).mp w
  obtain ⟨o,q,g0⟩ := T.branch M i0 j0 k0
  exact (l _).mpr ⟨m,_,q,p.full _ q _ m (.inr
    ⟨_,i0,_,j0,_,k0,g0,_,r0,r1,_,x0,x1,_,y0,y1,f⟩)⟩

theorem TreeTable.letters [Nonempty U] {R : Resource V c g} (p : TreeTable T R.tape h)
    (u : Sub V R.H.omega a) (v : Sub V a c) (l : RangeOf V a c h d) : Letters R a d := by
  have e := p.alphabet R.H.kp v l
  exact ⟨e.sub,fun _ m => e.ord _ (u _ m),e.ord,e.call⟩

theorem TreeTable.label {F : Tape V c} (p : TreeTable T F h) (l : RangeOf V a c h d)
    (m : Sub V z d) : Nonempty (Labeling V z a) := by
  refine ⟨fun x i => Graph.Entry V h i x,Def.entry (.const _) (.snd _ _) (ident.fst _),fun _ u => ((l _).mp (m _ u)).2,?_⟩
  intro x y i u v k r s
  exact (p.consistent _ k _ ((l _).mp (m _ v)).1 s).2 _ ((l _).mp (m _ u)).1 r

namespace Letters
variable {R : Resource V c g} (L : Letters R a d)
include L

theorem zero (p : Zero V z) : Mem V z d := by
  obtain ⟨x,l,q⟩ := R.H.least.1.1
  exact R.H.kp.zero_eq q p ▸ L.num _ l

theorem join (u : Mem V x d) (v : Mem V y d) (e : Adjoins V x y z) : Mem V z d := by
  obtain ⟨b,b0,q⟩ := R.safe.closed.add _ _ (L.sub _ u) (L.sub _ v)
  have w := R.H.ext b z fun t => (q t).trans (e t).symm
  obtain ⟨s,m,f⟩ := R.H.least.1.1
  obtain ⟨j,n,k⟩ := R.H.least.1.2 _ m
  exact L.call (L.num j n) u v (w ▸ b0) (.inr ⟨s,(k _).mpr (.inr rfl),k,.inl ⟨f,e⟩⟩)

theorem double (u : Mem V x d) (v : Mem V y d) (e : KDouble V z x y) : Mem V z d := by
  obtain ⟨b,m,n⟩ := R.H.least.1.1
  obtain ⟨s,l⟩ := R.H.kp.facts.double x x
  have j : Adjoins V b x s := fun t => (l t).trans (or_self_iff.trans (or_iff_right (n t)).symm)
  exact L.join (L.join (L.num _ m) u j) v fun t =>
    (e t).trans (or_congr ((l t).trans or_self_iff).symm Iff.rfl)

theorem pair (u : Mem V x d) (v : Mem V y d) (e : Graph.Pair V z x y) : Mem V z d := by
  obtain ⟨s,b,l,r,p⟩ := e
  exact L.double (L.double u u l) (L.double u v r) p

theorem node {j : ℕ} (u : Mem V n R.H.omega) (v : Mem V p d) (e : Parse.Node V f n j p) :
    Mem V f d := by
  obtain ⟨b,s,l,r,q⟩ := e
  exact L.pair (L.num _ u) (L.pair (L.num _ (R.H.tag _ q)) v r) l

variable [Nonempty U]

theorem formula (q : Parse.Well V f n) : Mem V f d := by
  obtain ⟨_,z,m,k⟩ := q
  have a : Def V {id} (fun x => Mem V x z → Mem V x d) := by kp_form
  refine R.H.descend a ?_ f m
  intro x four six i
  obtain ⟨l,p,o,r⟩ := k _ i
  have t := o _ R.H.least.1
  rcases r with ⟨e,x,y,b,lx,ly⟩|⟨e,j,_⟩|⟨e,x,y,b,⟨lx,_⟩,ly,_⟩|⟨e,_,_,j,_⟩
  · have u := R.H.ord.1 _ t
    have v := L.pair (L.num _ (u _ lx)) (L.num _ (u _ ly)) b
    exact e.elim (L.node t v) (L.node t v)
  · exact L.node t (four _ (e.down (i:=0) rfl) j) e
  · have l := six _ (e.down (i:=2) (Parse.Descent.below (k:=0) b (.inl rfl) rfl)) lx
    have r := six _ (e.down (i:=2) (Parse.Descent.below (k:=0) b (.inr rfl) rfl)) ly
    exact L.node t (L.pair l r b) e
  exact L.node t (four _ (e.down (i:=0) rfl) j) e

#print axioms formula
end Letters
end
end GapStudy.Separation
