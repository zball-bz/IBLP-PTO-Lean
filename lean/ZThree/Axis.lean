import ZThree.Hierarchy

/-! Internally well-ordered label domains. The numerical domain,
augmented old domain and lexicographic products are used for the
finite operation menu at every stage. -/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
open OneY.PairPTO.ACA
open Function
variable {M : Model} {B : Alphabet M} {X : Type} {Γ : Ctx M X}
    {x y z : M.R} {V : View M}

structure Axis (M : Model) where
  has : M.R → Prop
  lt : M.R → M.R → Prop

namespace Axis
structure Good (B : Alphabet M) (S : Axis M) : Prop where
  support : ∀ x, S.has x → B.C x
  linear : Linear M S.has S.lt
  wf : InternalWF M S.has S.lt

structure Defined (S : Axis M) : Prop where
  has : Unary (M:=M) S.has
  lt : Binary (M:=M) S.lt

structure Visible (Γ : Ctx M X) (K : X → Axis M) : Prop where
  has : One Γ (fun w => (K w).has)
  lt : Two Γ (fun w => (K w).lt)

theorem Defined.const {S : Axis M} (a : Defined S) (Γ : Ctx M X) :
    Visible Γ (fun _ => S) := ⟨One.fixed a.has,Two.fixed a.lt⟩

theorem Visible.atIndex {K : X → Axis M} (v : Visible Γ K) (z : X) :
    Defined (K z) := ⟨v.has.atIndex z,v.lt.atIndex z⟩

theorem Visible.comp {K : X → Axis M} {Y : Type} {Δ : Ctx M Y} {π : Y → X}
    (v : Visible Γ K) (m : Map Δ Γ π) : Visible Δ (K ∘ π) :=
  ⟨v.has.comp m,v.lt.comp m⟩

noncomputable section

def naturals (B : Alphabet M) : Axis M where
  has x := ∃ n, B.numeral n=x
  lt x y := ∃ n m, B.numeral n=x ∧ B.numeral m=y ∧ M.pred lessIndex n m

theorem nat_order (B : Alphabet M) {n m : M.N} :
    (naturals B).lt (B.numeral n) (B.numeral m) ↔ M.pred lessIndex n m := by
  constructor
  · rintro ⟨_,_,e,f,h⟩
    obtain rfl := B.numeral_inj e
    obtain rfl := B.numeral_inj f
    exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem nat_def (B : Alphabet M) : Defined (naturals B) := by
  constructor
  · intro X Γ x h
    refine exN ?_
    intro Y Δ π m n t
    exact B.numeral_def t (m.real h)
  intro X Γ x y u v
  refine exN ?_
  intro Y Δ π m n s
  refine exN ?_
  intro Z Θ ρ k q t
  have w := k.num s
  exact (B.numeral_def w ((m.trans k).real u)).and
    ((B.numeral_def t ((m.trans k).real v)).and (Simple.rel lessIndex w t))

theorem nat_good (B : Alphabet M) : Good B (naturals B) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact B.c_num i
  · constructor
    · rintro _ ⟨i,rfl⟩ h
      exact B.ar.linear.irrefl _ ((nat_order B).mp h)
    · rintro _ _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩ h l
      exact (nat_order B).mpr (B.ar.linear.trans _ _ _ ((nat_order B).mp h) ((nat_order B).mp l))
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    by_cases h : M.pred lessIndex i j
    · exact .inl ((nat_order B).mpr h)
    by_cases k : M.pred lessIndex j i
    · exact .inr (.inr ((nat_order B).mpr k))
    exact .inr (.inl (congrArg _ (B.ar.linear.trichotomous _ _ h k)))
  rintro F ⟨_,⟨n,rfl⟩,p⟩
  by_contra h
  have t : Simple (numCtx M) (fun i => ¬M.upper (B.numeral i) F) :=
    (((num (numId M)).numeral B).elem (Term.const _)).neg
  refine (t.toDef true 0).strong B.ar.model (zero_iff.mpr B.low) ?_ n p
  intro i e v
  apply h
  refine ⟨_,⟨i,rfl⟩,v,?_⟩
  rintro _ ⟨j,rfl⟩ a
  exact e j ((nat_order B).mp a)

def arguments (B : Alphabet M) (S : View M) : Axis M where
  has x := S.has x ∨ ((¬∃ z, S.has z) ∧ x=B.numeral B.zero)
  lt := S.lt

theorem args (B : Alphabet M) (S : View M) : ∃ x, (arguments B S).has x := by
  by_cases h : ∃ z, S.has z
  · obtain ⟨x,t⟩ := h
    exact ⟨_,.inl t⟩
  exact ⟨_,.inr ⟨h,rfl⟩⟩

theorem args_def (B : Alphabet M) {S : X → View M} (v : View.Visible Γ S) :
    Visible Γ (fun x => arguments B (S x)) := by
  refine ⟨⟨?_⟩,v.lt⟩
  intro Y Δ π m x p
  refine (v.has.test m p).or (Simple.and (Simple.neg (exR ?_)) (Simple.eqR p (Term.const _)))
  intro Z Θ ρ n y q
  exact v.has.test (m.trans n) q

theorem args_good (h : View.Good B V) : Good B (arguments B V) := by
  by_cases s : ∃ i, V.has i
  · have e : (arguments B V).has = V.has :=
      funext fun _ => propext ⟨fun l => l.resolve_right (fun n => n.1 s),fun l => .inl l⟩
    constructor
    · rw [e];exact h.support
    · rw [e];exact h.linear
    rw [e];exact h.wf
  have point (x) (a : (arguments B V).has x) : x=B.numeral B.zero :=
    (a.resolve_left fun t => s ⟨_,t⟩).2
  have none (x y) : ¬(arguments B V).lt x y := fun n => s ⟨_,(h.restricted _ _ n).1⟩
  refine ⟨fun x d => (point x d).symm ▸ B.c_num _,
    ⟨fun _ _ => none _ _,fun x y _ _ _ _ p => (none x y p).elim,
      fun x y a b => .inr (.inl ((point _ a).trans (point _ b).symm))⟩,?_⟩
  rintro F ⟨x,l,m⟩
  exact ⟨_,l,m,fun _ _ h => (none _ _ h).elim⟩

end
#print axioms nat_good
#print axioms args_good
end Axis
end GapStudy.ThreeSort.Local
