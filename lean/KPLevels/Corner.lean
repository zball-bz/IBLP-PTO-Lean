import KPLevels.Wellorder

/-! Pairs of ordinals ordered by maximum coordinate, then by the
two coordinates. This is an internal order with the Cartesian
square as its set-sized domain. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def Corner (V : Relation U) (a z m i j : U) :=
  Mem V m a ∧ Mem V i a ∧ Mem V j a ∧ Graph.Pair V z i j ∧
    (m=i ∨ m=j) ∧ Upto V m i ∧ Upto V m j

def Ahead (V : Relation U) (m i j n x y : U) :=
  Mem V m n ∨ m=n ∧ (Mem V i x ∨ i=x ∧ Mem V j y)

def PairBefore (V : Relation U) (a z w : U) :=
  ∃ m, Mem V m a ∧ ∃ i, Mem V i a ∧ ∃ j, Mem V j a ∧ Corner V a z m i j ∧
  ∃ n, Mem V n a ∧ ∃ x, Mem V x a ∧ ∃ y, Mem V y a ∧ Corner V a w n x y ∧
    Ahead V m i j n x y

theorem check_Corner [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1)
    (a2 : Term Γ f2) (a3 : Term Γ f3) (a4 : Term Γ f4) :
    Def V Γ (fun z => Corner V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z)) := by
  unfold Corner;kp_form

theorem check_Ahead (a0 : Term Γ f0) (a1 : Term Γ f1)
    (a2 : Term Γ f2) (a3 : Term Γ f3) (a4 : Term Γ f4) (a5 : Term Γ f5) :
    Def V Γ (fun z => Ahead V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z)) := by
  unfold Ahead;kp_form

theorem check_PairBefore [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => PairBefore V (f0 z) (f1 z) (f2 z)) := by unfold PairBefore;kp_form

theorem Corner.in_square (p : Corner V a z m i j) (d : Square V a b) : Mem V z b :=
  (d _).mpr ⟨i,p.2.1,j,p.2.2.1,p.2.2.2.1⟩

theorem Corner.unique (p : Corner V a z m i j) (q : Corner V a z n x y)
    (M : KP V) : m=n ∧ i=x ∧ j=y := by
  obtain ⟨h,r,s,t,l,k,u⟩ := p
  obtain ⟨h',r',s',t',l',k',u'⟩ := q
  obtain ⟨rfl,rfl⟩ := t.injective t'
  have e : Upto V n m := l.elim (fun v => v.symm ▸ k') (fun v => v.symm ▸ u')
  have f : Upto V m n := l'.elim (fun v => v.symm ▸ k) (fun v => v.symm ▸ u)
  exact ⟨e.elim (fun k => (f.resolve_left (M.asymmetric k)).symm) id,rfl,rfl⟩

theorem KP.max_pair (M : KP V) [Nonempty U] (o : Head.Ord V a) (l : Mem V i a)
    (r : Mem V j a) (p : Graph.Pair V z i j) : ∃m, Corner V a z m i j := by
  rcases M.compare (PairLex.member_ord o l) (PairLex.member_ord o r) with h|rfl|h
  · exact ⟨j,r,l,r,p,.inr rfl,.inl h,.inr rfl⟩
  · exact ⟨i,l,l,l,p,.inl rfl,.inr rfl,.inr rfl⟩
  exact ⟨i,l,l,r,p,.inl rfl,.inr rfl,.inl h⟩

theorem KP.corner (M : KP V) [Nonempty U] (o : Head.Ord V a) (d : Square V a b)
    (p : Mem V z b) : ∃m i j, Corner V a z m i j := by
  obtain ⟨i,l,j,r,k⟩ := (d _).mp p
  obtain ⟨m,h⟩ := M.max_pair o l r k
  exact ⟨m,i,j,h⟩

theorem Corner.before (p : Corner V a z m i j) (q : Corner V a w n x y)
    (e : Ahead V m i j n x y) : PairBefore V a z w :=
  ⟨_,p.1,_,p.2.1,_,p.2.2.1,p,_,q.1,_,q.2.1,_,q.2.2.1,q,e⟩

theorem PairBefore.keys (h : PairBefore V a z w) : ∃ m i j n x y,
    Corner V a z m i j ∧ Corner V a w n x y ∧ Ahead V m i j n x y := by
  obtain ⟨_,_,_,_,_,_,p,_,_,_,_,_,_,q,e⟩ := h
  exact ⟨_,_,_,_,_,_,p,q,e⟩

theorem Ahead.trans (p : Ahead V m i j n x y) (q : Ahead V n x y k u v)
    (h : Corner V a z k u v) (o : Head.Ord V a) : Ahead V m i j k u v := by
  rcases p with l|⟨rfl,l⟩ <;> rcases q with r|⟨rfl,r⟩
  · exact .inl (o.2 _ h.1 _ r _ l)
  · exact .inl l
  · exact .inl r
  refine .inr ⟨rfl,?_⟩
  rcases l with l|⟨rfl,l⟩ <;> rcases r with r|⟨rfl,r⟩
  · exact .inl (o.2 _ h.2.1 _ r _ l)
  · exact .inl l
  · exact .inl r
  exact .inr ⟨rfl,o.2 _ h.2.2.1 _ r _ l⟩

#print axioms Corner.unique
end
end GapStudy.Separation
