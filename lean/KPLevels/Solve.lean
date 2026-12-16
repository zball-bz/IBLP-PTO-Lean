import KPLevels.Recursor

/-! Assemble a compatible strict past, then add a single row.
The induction formula is first order. The step requests and the
test of a claimed prefix are both bounded. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d f g h i j k l m n o p q r s t u v w x y z η : U}
namespace Recursor
variable (R : Recursor V d r a) (M : KP V) [Nonempty U]
    (e : Linear V d r) (k0 : Rank V d r b f)
include M e k0

theorem assemble (k : Sub V s d)
    (down : ∀i, Mem V i s → ∀j, Mem V j d → Graph.Entry V r j i → Mem V j s)
    (exists_for : ∀i, Mem V i s → ∃g, Correct R i g) :
    ∃g, RecursOn R s g := by
  obtain ⟨c,z⟩ := M.collection (check_Correct R (ident.fst _) (.snd _ _)) s exists_for
  let P := fun i x => ∃h, Mem V h c ∧ Correct R i h ∧ Graph.Entry V h i x
  obtain ⟨g,t⟩ := M.relation s a (R:=P) (D1.bounded (by unfold P;kp_form))
  have cur {i h} (m : Mem V i s) (p : Correct R i h) :
      ∀x, Mem V x a → (Graph.Entry V g i x ↔ Graph.Entry V h i x) := by
    intro x v
    refine (t _ _).trans ?_
    constructor
    · rintro ⟨_,_,u,_,q,l⟩
      exact (q.same M e k0 p (k _ m) _ v).mp l
    intro u
    obtain ⟨h',w,q⟩ := z _ m
    exact ⟨m,v,_,w,q,(p.same M e k0 q (k _ m) _ v).mp u⟩
  refine ⟨g,?_⟩
  intro i m x v
  obtain ⟨h,_,p⟩ := z _ m
  refine (cur m p x v).trans ((p _ (k _ m) (.inr rfl) x v).trans ?_)
  apply R.past (k _ m) v
  intro j l q y u
  exact (cur (down _ m _ l q) (p.cut e (k _ m) l (.inl q)) y u).symm

theorem extend (m : Mem V i d)
    (prev : ∀j, Mem V j d → Graph.Entry V r j i → ∃h, Correct R j h) :
    ∃h, Correct R i h := by
  obtain ⟨s,u⟩ := M.separate d (Def.entry (.const r) ident (.const i))
  have k : Sub V s d := fun _ m => ((u _).mp m).1
  have down : ∀j, Mem V j s → ∀k, Mem V k d → Graph.Entry V r k j → Mem V k s :=
    fun _ v _ w q => (u _).mpr ⟨w,e.trans _ _ _ w (k _ v) m q ((u _).mp v).2⟩
  obtain ⟨g,t⟩ := R.assemble M e k0 k down
    (fun _ h => prev _ (k _ h) ((u _).mp h).2)
  let P := fun j x => (Mem V j s ∧ Graph.Entry V g j x) ∨ (j=i ∧ R.op i x g)
  obtain ⟨h,v⟩ := M.relation d a (R:=P) (D1.bounded (by unfold P;kp_form))
  have old {j} (n : Mem V j s) (x) (y : Mem V x a) :
      Graph.Entry V h j x ↔ Graph.Entry V g j x := by
    refine (v _ _).trans ?_
    have ne : j≠i := fun t => e.irrefl i m (t ▸ ((u _).mp n).2)
    exact ⟨fun f => (f.2.2.resolve_right (fun t => ne t.1)).2,
      fun p => ⟨k _ n,y,.inl ⟨n,p⟩⟩⟩
  refine ⟨h,?_⟩
  intro j l q x r0
  have op : R.op j x h ↔ R.op j x g :=
    R.past l r0 (fun z w r => old ((u _).mpr ⟨w,q.down e m l w r⟩))
  refine Iff.trans ?_ op.symm
  rcases q with p|rfl
  · have n := (u _).mpr ⟨l,p⟩
    exact (old n _ r0).trans (t _ n _ r0)
  refine (v _ _).trans ?_
  exact ⟨fun s => (s.2.2.resolve_left (fun m => e.irrefl _ l ((u _).mp m.1).2)).2,
    fun t => ⟨l,r0,.inr ⟨rfl,t⟩⟩⟩

theorem solve : ∃g, RecursOn R d g := by
  have test : E1 V {id} (fun i => ∃g, Correct R i g) :=
    E1.some (check_Correct R (ident.fst id) (.snd _ _))
  exact R.assemble M e k0 (fun _ q => q) (fun _ _ _ p _ => p)
    (k0.induction M test.first (fun _ m => R.extend M e k0 m))

theorem unique (u : RecursOn R d g) (v : RecursOn R d h) (m : Mem V i d) (n : Mem V x a) :
    Graph.Entry V g i x ↔ Graph.Entry V h i x := by
  have p : Correct R i g := fun _ k _ => u _ k
  have q : Correct R i h := fun _ k _ => v _ k
  exact p.same M e k0 q m x n

#print axioms solve
#print axioms unique
end Recursor
end
end GapStudy.Separation
