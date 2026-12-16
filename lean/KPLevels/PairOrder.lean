import KPLevels.Corner

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

namespace PairBefore

theorem trans (M : KP V) (o : Head.Ord V a) (p : PairBefore V a x y)
    (q : PairBefore V a y z) : PairBefore V a x z := by
  obtain ⟨_,_,_,_,_,_,l,r,e⟩ := p.keys
  obtain ⟨_,_,_,_,_,_,j,k,f⟩ := q.keys
  obtain ⟨rfl,rfl,rfl⟩ := r.unique j M
  exact l.before k (e.trans f k o)

theorem irrefl (M : KP V) : ¬PairBefore V a z z := by
  intro h
  obtain ⟨_,_,_,_,_,_,l,r,e⟩ := h.keys
  obtain ⟨rfl,rfl,rfl⟩ := l.unique r M
  rcases e with h|⟨_,h|⟨_,h⟩⟩ <;> exact M.no_self _ h

theorem line (M : KP V) [Nonempty U] (o : Head.Ord V a) (p : Corner V a z m i j)
    (q : Corner V a w n x y) : PairBefore V a z w ∨ z=w ∨ PairBefore V a w z := by
  rcases M.compare (PairLex.member_ord o p.1) (PairLex.member_ord o q.1) with h|rfl|h
  · exact .inl (p.before q (.inl h))
  · rcases M.compare (PairLex.member_ord o p.2.1) (PairLex.member_ord o q.2.1) with h|rfl|h
    · exact .inl (p.before q (.inr ⟨rfl,.inl h⟩))
    · rcases M.compare (PairLex.member_ord o p.2.2.1) (PairLex.member_ord o q.2.2.1) with h|rfl|h
      · exact .inl (p.before q (.inr ⟨rfl,.inr ⟨rfl,h⟩⟩))
      · exact .inr (.inl ((M.facts.pair_eq p.2.2.2.1).trans (M.facts.pair_eq q.2.2.2.1).symm))
      exact .inr (.inr (q.before p (.inr ⟨rfl,.inr ⟨rfl,h⟩⟩)))
    exact .inr (.inr (q.before p (.inr ⟨rfl,.inl h⟩)))
  exact .inr (.inr (q.before p (.inl h)))

end PairBefore

structure Plane (V : Relation U) (a b : U) : Prop where
  ord : Head.Ord V a
  square : Square V a b

namespace Plane
variable (p0 : Plane V a b) (M : KP V) [Nonempty U]

def order : Chain V where
  node x := Mem V x b
  lt := PairBefore V a
  box _ := b
  nodes := D1.bounded (Def.mem ident (.const _))
  defined := D1.bounded (by kp_form)
  term := .const _
  domain := fun _ _ h => by
    obtain ⟨_,_,_,_,_,_,p,q,_⟩ := h.keys
    exact ⟨p.in_square p0.square,q.in_square p0.square⟩
  bound := fun _ _ h => by
    obtain ⟨_,_,_,_,_,_,p,_⟩ := h.keys
    exact p.in_square p0.square
  trans := fun _ _ _ => PairBefore.trans M p0.ord
  irrefl := fun _ => PairBefore.irrefl M
  line := fun _ _ f g => by
    obtain ⟨_,_,_,p⟩ := M.corner p0.ord p0.square f
    obtain ⟨_,_,_,q⟩ := M.corner p0.ord p0.square g
    exact PairBefore.line M p0.ord p q

def Trouble (m i j : U) :=
  ∃z, Corner V a z m i j ∧ (p0.order M).Bad z

theorem trouble_fo (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    FO V Γ (fun z => p0.Trouble M (f0 z) (f1 z) (f2 z)) := by
  unfold Trouble
  apply foSome
  exact (FO.small (check_Corner (.const _) (.snd _ _) (u.fst id) (v.fst id) (w.fst id))).both
    ((Chain.bad_test M (p0.order M)).first.comp (one_map (.snd _ _)))

#print axioms trouble_fo
end Plane

namespace Plane
variable (p0 : Plane V a b) (M : KP V) [Nonempty U]

theorem ranked (l : Mem V z b) : (p0.order M).Good z := by
  by_contra h
  obtain ⟨m,i,j,t⟩ := M.corner p0.ord p0.square l
  have dm : FO V {id} (fun m => ∃ i j, p0.Trouble M m i j) := by
    apply foSome;apply foSome
    apply p0.trouble_fo <;> kp_form
  obtain ⟨n,⟨i',j',p⟩,mn⟩ := M.minimal dm ⟨m,i,j,z,t,l,h⟩
  have di : FO V {id} (fun i => ∃j, p0.Trouble M n i j) := by
    apply foSome;apply p0.trouble_fo <;> kp_form
  obtain ⟨u,⟨j'',q⟩,mu⟩ := M.minimal di ⟨i',j',p⟩
  have dj : FO V {id} (fun j => p0.Trouble M n u j) := p0.trouble_fo M (.const _) (.const _) ident
  obtain ⟨v,⟨w,e,d⟩,mv⟩ := M.minimal dj ⟨j'',q⟩
  obtain ⟨y,r,s⟩ := Chain.one_worse M d.1 d.2
  have e' : PairBefore V a y w := r
  obtain ⟨a0,b0,c0,_,_,_,k,p,f⟩ := e'.keys
  obtain ⟨rfl,rfl,rfl⟩ := e.unique p M
  have b1 : p0.Trouble M a0 b0 c0 := ⟨y,k,k.in_square p0.square,s⟩
  rcases f with m|⟨rfl,m|⟨rfl,m⟩⟩
  · exact mn _ m ⟨_,_,b1⟩
  · exact mu _ m ⟨_,b1⟩
  exact mv _ m b1

#print axioms ranked
end Plane
end
end GapStudy.Separation
