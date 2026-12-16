/- Adapted from OneYTruth/Gap/ValAbsolute.lean, Phyrion1343/WO-PTO-Lean
   b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0, see
   ../LICENSE-WO-PTO-Lean. Here only KP and its natural number
   object are used. No HeadData structure is assumed. -/
import KPLevels.Paths

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}
namespace Valuation
open Val Val.Bounded
variable {f v : U}

theorem base (H : Core V) (L : Val.Local V a v) (m : Empty V n) :
    Prefix V a v f n := by
  obtain ⟨e,l,t⟩ := L.2.1
  obtain ⟨b,_,g,r⟩ := L.1 _ l
  have eq : b = n := by
    apply H.ext
    intro z
    have empty : ¬Mem V z b := by
      intro u
      obtain ⟨_,⟨s,b',_⟩,_⟩ := g.2 z u
      exact t _ b'
    exact iff_of_false empty (m _)
  exact ⟨e,l,⟨eq ▸ g,r⟩,fun z b => (t z b).elim⟩

theorem extend (H : Core V) (L : Val.Local V a v) (given : GraphOn V a f n)
    {m p : U} (pn : Mem V p n) (s : Check.Succ V p m)
    (ok : Prefix V a v f p) : Prefix V a v f m := by
  obtain ⟨g,hg,⟨len,_⟩,sub⟩ := ok
  obtain ⟨x,e,_⟩ := given.1.2 p pn
  obtain ⟨w,hw,app⟩ := L.2.2 g hg x (given.2 _ _ e)
  obtain ⟨q,_,d,r⟩ := L.1 w hw
  have next := H.append_length app len d
  have eq := H.ext q m fun z => (next z).trans (s z).symm
  refine ⟨w,hw,⟨eq ▸ d,r⟩,?_⟩
  obtain ⟨u,_,g',_,a'⟩ := app
  obtain rfl := H.same_length len g'
  intro z hz
  rcases (a' _).mp hz with old|new
  · exact sub _ old
  obtain ⟨b,mb,hb⟩ := e
  exact (H.same_pair new hb).symm ▸ mb

/-- A shortest missing length is impossible. Quantification over
potential prefixes only ranges over the candidate set. -/

theorem prefixes [Nonempty U] (H : Core V) (L : Val.Local V a v) (hn : Val.Finite V n)
    (given : GraphOn V a f n) : Prefix V a v f n := by
  let P := fun m => (Mem V m n ∨ m=n) ∧ ¬Prefix V a v f m
  have d : Def V {id} P := by
    let σ : ℕ → U → U := fun i x => if i=0 then x else if i=8 then f else
      if i=9 then n else if i=10 then a else v
    refine ⟨_,missing_small,σ,?_,fun _ => missing_real⟩
    intro i
    unfold σ
    split
    · exact ident
    exact .const _
  by_contra no
  obtain ⟨m,⟨l,b⟩,k⟩ := H.kp.minimal (FO.small d) ⟨n,.inr rfl,no⟩
  have t := hn _ H.least.1
  have w : Mem V m H.omega :=
    l.elim (fun u => H.ord.1 _ t _ u) (fun e => e.symm ▸ t)
  rcases H.shape w with e|⟨p,r,s⟩
  · exact b (base H L e)
  have u := l.elim (fun e => H.ord.2 _ t _ e _ r) (fun e => e ▸ r)
  have g : Prefix V a v f p := of_not_not fun z => k p r ⟨.inl u,z⟩
  exact b (extend H L given u s g)

variable [Nonempty U]
theorem full (H : Core V) (L : Val.Local V a v) (fn : FunctionTo V a f) : Mem V f v := by
  obtain ⟨n,num,len,rng⟩ := fn
  obtain ⟨g,m,⟨d,_⟩,sub⟩ := prefixes H L num (f := f) ⟨len,rng⟩
  have eq : f = g := by
    apply H.ext
    intro z
    refine ⟨fun l => ?_,sub z⟩
    obtain ⟨i,y,b,p⟩ := len.1 z l
    obtain ⟨u,⟨t,mt,q⟩,_⟩ := d.2 i b
    obtain rfl := len.single (x := i) (y := y) (z := u) ⟨z,l,p⟩ ⟨t,sub t mt,q⟩
    exact (H.same_pair p q).symm ▸ mt
  exact eq.symm ▸ m

theorem complete (H : Core V) : Val.Domain V a v ↔ Val.Local V a v :=
  ⟨fun h => ⟨fun f => (h.1 f).mp,h.2⟩,
    fun h => ⟨fun f => ⟨h.1 f,full H h⟩,h.2⟩⟩

#print axioms complete
end Valuation
end
end GapStudy.Separation
