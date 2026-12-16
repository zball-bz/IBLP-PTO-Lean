import ZThree.GraphLaws

/-! Partial strictly increasing maps whose domain is an initial
part of the specified source. The maps are also required to send
ordinals to ordinals. Unused tails can now be dropped literally.
-/
namespace GapStudy.ThreeSort.Local.Obj.Branch
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D]
    {S : Space D} {a b c g h k x y z u v : Obj D} {f : Obj D → Obj D}

def AllBelow (a g : Obj D) := ∀ x, before x a → ∃ y, At g x y

structure Segment (a g : Obj D) : Prop where
  bare : Bare g
  dom : ∀ ⦃x y⦄, At g x y → before x a
  unique : ∀ ⦃x y z⦄, At g x y → At g x z → y=z
  prev : ∀ ⦃x y⦄, At g x y → AllBelow x g
  strict : ∀ ⦃x y u v⦄, At g x u → At g y v → before x y → before u v
  ordinal : ∀ ⦃x y⦄, At g x y → Ordinal x → Ordinal y

structure Total (a g : Obj D) : Prop extends Segment a g where
  all : AllBelow a g

namespace Segment
variable (t : Segment a g)
include t

theorem single : SingleOn (lowerSet a) g := by
  refine ⟨?_,fun _ _ _ p q => t.unique p q⟩
  intro z u
  obtain ⟨x,y,rfl⟩ := t.bare z u
  exact ⟨_,(lower_iff _ _).mpr (t.dom u),_,rfl⟩

theorem cut (b : Obj D) : Segment b (trim b g) := by
  refine ⟨(trimmed _ _).1,fun _ _ q => (at_trim.mp q).1,
    fun _ _ _ p q => t.unique (at_trim.mp p).2 (at_trim.mp q).2,?_,
    fun _ _ _ _ p q => t.strict (at_trim.mp p).2 (at_trim.mp q).2,
    fun _ _ q => t.ordinal (at_trim.mp q).2⟩
  intro x y k z l
  obtain ⟨w,m⟩ := t.prev (at_trim.mp k).2 z l
  exact ⟨w,at_trim.mpr ⟨trans l (at_trim.mp k).1,m⟩⟩

theorem reduced (b : Obj D) : Segment a (prune b g) := by
  refine ⟨(pruned _ _).1,fun _ _ q => t.dom (at_prune.mp q).2,
    fun _ _ _ p q => t.unique (at_prune.mp p).2 (at_prune.mp q).2,?_,
    fun _ _ _ _ p q => t.strict (at_prune.mp p).2 (at_prune.mp q).2,
    fun _ _ q => t.ordinal (at_prune.mp q).2⟩
  intro x y k z l
  obtain ⟨u,h⟩ := at_prune.mp k
  obtain ⟨w,m⟩ := t.prev h z l
  exact ⟨w,at_prune.mpr ⟨trans (t.strict m h l) u,m⟩⟩

theorem join (p : Segment b h) : Segment a (chain g h) := by
  refine ⟨(chained _ _).1,?_,?_,?_,?_,?_⟩
  · intro x y k
    obtain ⟨_,m,_⟩ := at_chain.mp k
    exact t.dom m
  · intro x y z k l
    obtain ⟨_,m,u⟩ := at_chain.mp k
    obtain ⟨_,n,v⟩ := at_chain.mp l
    obtain rfl := t.unique m n
    exact p.unique u v
  · intro x y k z l
    obtain ⟨u,m,n⟩ := at_chain.mp k
    obtain ⟨w,e⟩ := t.prev m z l
    obtain ⟨v,q⟩ := p.prev n _ (t.strict e m l)
    exact ⟨v,at_chain.mpr ⟨w,e,q⟩⟩
  · intro x y u v k l b
    obtain ⟨_,m,r⟩ := at_chain.mp k
    obtain ⟨_,n,s⟩ := at_chain.mp l
    exact p.strict r s (t.strict m n b)
  intro x y k o
  obtain ⟨_,m,r⟩ := at_chain.mp k
  exact p.ordinal r (t.ordinal m o)

theorem trim_self : trim a g=g :=
  (trimmed _ _).1.eq t.bare fun _ _ =>
    at_trim.trans (and_iff_right_of_imp fun p => t.dom p)

theorem below (k : At g x y) : Total x (trim x g) :=
  ⟨t.cut x,fun _ l => (t.prev k _ l).imp fun _ n => at_trim.mpr ⟨l,n⟩⟩

theorem align (k : At g x y) (h : Obj D) :
    chain (trim x g) (trim y h)=trim x (chain g h) := by
  rw [trim_chain,chain_initial h (fun _ _ z =>
    t.strict (at_trim.mp z).2 k (at_trim.mp z).1)]

theorem agrees_below (k : At g x y) (q : before y b) : trim x (prune b g)=trim x g := by
  refine (trimmed _ _).1.eq (trimmed _ _).1 ?_
  intro z w
  simp only [at_trim,at_prune]
  exact and_congr_right fun m => and_iff_right_of_imp fun r => trans (t.strict r k m) q

end Segment

theorem Total.extension (t : Total a g) (h' : Segment a h) (m : Sub g h) : g=h := by
  refine t.bare.eq h'.bare fun x y => ⟨m _,?_⟩
  intro e
  obtain ⟨z,q⟩ := t.all _ (h'.dom e)
  exact h'.unique (m _ q) e ▸ q

theorem Total.join (u : Total a g) (v : Total b h)
    (k : ∀ ⦃x y⦄, At g x y → before y b) : Total a (chain g h) := by
  refine ⟨u.toSegment.join v.toSegment,?_⟩
  intro x m
  obtain ⟨y,p⟩ := u.all _ m
  obtain ⟨z,q⟩ := v.all _ (k p)
  exact ⟨z,at_chain.mpr ⟨_,p,q⟩⟩

#print axioms Segment.join
#print axioms Segment.agrees_below
#print axioms Total.extension
end GapStudy.ThreeSort.Local.Obj.Branch
