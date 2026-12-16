import ZThree.Achievable

/-! Meeting a countable family of requirements. At a numerical
index with no assigned request the current condition is unchanged.
The successor operation is total on the whole scope so it can be
used directly by the recursion theorem. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {a μ P p t g i : Obj D} {R : Obj D → Obj D → Prop}
    {X : Type} {τ : Input D X} {u v w : X → Obj D}

def Provides (P : Obj D) (R : Obj D → Obj D → Prop) (t : Obj D) :=
  ∀ x p, mem x t → mem p t → mem p P → ∃ q, mem q t ∧ mem q P ∧ Sub p q ∧ R x q

theorem provides_demand (s : Setting W a μ) (v : W.has P) (b : Sub P a)
    (r : Request P R) (d : LocalRelation W R) : Demand W a μ (Provides P R) := by
  let F := fun x : Obj D × Obj D => fun q => mem q P ∧ Sub x.2 q ∧ R x.1 q
  have p : Plain W (extra (TwoArgs D)) (fun w => F w.1 w.2) := by
    let t := Mark.snd W (TwoArgs D)
    exact (Plain.mem t (Mark.const v)).and
      ((sub_plain (Mark.right W).fst t).and (d (Mark.left W).fst t))
  refine ((Track.two s).reflect (P:=F) s p).weaken ?_
  intro t _ _ h x p m l k
  obtain ⟨q,w,e⟩ := r.dense x p k
  exact h _ (in_two m l) ⟨q,b _ w.1,w.1,w.2,e⟩

def Offer (P t g : Obj D) (R : Obj D → Obj D → Prop) (i p q : Obj D) :=
  mem q t ∧ mem q P ∧ Sub p q ∧ ∃ x, mem x t ∧ At g i x ∧ R x q

def Schedule (P t g : Obj D) (R : Obj D → Obj D → Prop) (i p q : Obj D) :=
  First (Offer P t g R i p) q ∨ (q=p ∧ ¬∃ v, mem v t ∧ Offer P t g R i p v)

theorem offer_plain (d : LocalRelation W R) (h : W.has P) (a : W.has t) (l : W.has g)
    (i : Mark W τ u) (p : Mark W τ v) (q : Mark W τ w) :
    Plain W τ (fun z => Offer P t g R (u z) (v z) (w z)) := by
  refine (Plain.mem q (Mark.const a)).and ((Plain.mem q (Mark.const h)).and
    ((sub_plain p q).and (Plain.existsPart false (Mark.const a) ?_)))
  intro Y υ π m x k
  exact (Plain.entry (Mark.const l) (m.pull i) k).and (d k (m.pull q))

theorem schedule_plain (d : LocalRelation W R) (h : W.has P) (a : W.has t) (l : W.has g)
    (i : Mark W τ u) (p : Mark W τ v) (q : Mark W τ w) :
    Plain W τ (fun z => Schedule P t g R (u z) (v z) (w z)) := by
  refine ((offer_plain d h a l i p q).and (Plain.forallPart true q ?_)).or
    ((Plain.eq q p).and (Plain.neg (Plain.existsPart false (Mark.const a) ?_)))
  · intro Y υ π m x k
    exact (offer_plain d h a l (m.pull i) (m.pull p) k).neg
  intro Y υ π m x k
  exact offer_plain d h a l (m.pull i) (m.pull p) k

theorem schedule (n : Numerical W) (d : LocalRelation W R) (h : W.has P) (a : W.has t) (l : W.has g) :
    Operation W (Schedule P t g R) := by
  refine ⟨fun _ _ _ _ _ i p q => (schedule_plain d h a l i p q).grade _ _,?_,?_⟩
  · intro i p m u
    by_cases k : ∃ v, mem v t ∧ Offer P t g R i p v
    · have s : Predicate W (Offer P t g R i p) :=
        fun y => (offer_plain d h a l (Mark.const (Scope.down n.omega m)) (Mark.const u) y).fast
      obtain ⟨v,e,q⟩ := k
      obtain ⟨w,p,r⟩ := first_in s ⟨_,Scope.down a e,q⟩
      exact ⟨_,p,.inl r⟩
    exact ⟨_,u,.inr ⟨rfl,k⟩⟩
  rintro i p q v _ _ _ _ (s|⟨e,s⟩) (w|⟨f,w⟩)
  · exact s.unique w
  · exact (w ⟨_,s.1.1,s.1⟩).elim
  · exact (s ⟨_,w.1.1,w.1⟩).elim
  exact e.trans f.symm

theorem Schedule.persists {q : Obj D} (s : Schedule P t g R i p q) :
    Sub p q ∧ (mem p t → mem q t) ∧ (mem p P → mem q P) := by
  rcases s with h|⟨rfl,_⟩
  · exact ⟨h.1.2.2.1,fun _ => h.1.1,fun _ => h.1.2.1⟩
  exact ⟨.refl _,id,id⟩

theorem Schedule.satisfies {q x : Obj D} (s : Schedule P t g R i p q) (v : Provides P R t)
    (d : Onto (omegaObj D) t g) (m : Here i) (a : mem x t) (e : At g i x)
    (u : mem p t) (l : mem p P) : R x q := by
  rcases s with h|⟨rfl,h⟩
  · obtain ⟨y,b,n,w⟩ := h.1.2.2.2
    exact d.2 _ m _ b _ a n e ▸ w
  obtain ⟨q,k,y,f,r⟩ := v _ _ a u l
  exact (h ⟨q,k,k,y,f,x,a,e,r⟩).elim

#print axioms schedule
#print axioms Schedule.satisfies
end GapStudy.ThreeSort.Local.Obj
