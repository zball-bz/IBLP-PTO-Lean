import KPLevels.Truth
import OneYTruth.Gap.HistorySlice
/- Adapted from OneYTruth/Gap/HistoryUnique.lean, Phyrion1343/WO-PTO-Lean
   b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0, see
   ../LICENSE-WO-PTO-Lean. Here only KP and its natural number
   object are used. No HeadData structure is assumed. -/

namespace OmegaY.PTO.Gap.Thin.Levels
open OneY.PairPTO.ACA.Second Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {η θ g k a b v w t s i j z u : U}
open GapStudy.Separation BoundedDef

theorem Triple.kp_same (H : GapStudy.Separation.Core V) (l : Triple V z i a v t)
    (r : Triple V u i a v t) : z = u := by
  obtain ⟨_,_,p,q,h⟩ := l
  obtain ⟨_,_,p',q',h'⟩ := r
  obtain rfl := H.same_pair h h'
  obtain rfl := H.same_pair q q'
  exact H.same_pair p p'

theorem Def.kp_subset {L : Local U} (H : GapStudy.Separation.Core V) (l : Def V L a b w s)
    (r : Def V L v b w s) {x : U} (m : Mem V x a) : Mem V x v := by
  obtain ⟨f,p,g,e⟩ := l.1 _ m
  obtain ⟨y,z,q⟩ := r.2 f p g
  obtain rfl := H.ext x y fun u => (e u).trans (q u).symm
  exact z

theorem Def.kp_unique {L : Local U} (H : GapStudy.Separation.Core V) (l : Def V L a b w s)
    (r : Def V L v b w s) : a = v :=
  H.ext _ _ fun _ => ⟨l.kp_subset H r,r.kp_subset H l⟩

namespace History

theorem kp_next_level (H : GapStudy.Separation.Core V) (l : Runs V η g z) (r : Runs V θ k u)
    (p : Row V g i a v t) (q : Row V k i b w s)
    (old : ∀ j, Mem V j i → Same V g k j) : a = b := by
  obtain ⟨m,_,_,e,h,d⟩ := l.2.2.2.1 _ _ _ _ p
  obtain ⟨_,_,_,f,y,c⟩ := r.2.2.2.1 _ _ _ _ q
  by_cases empty : Vacant V i
  · exact H.ext _ _ fun _ => iff_of_false (e empty _) (f empty _)
  by_cases pred : ∃ j, Before V j i
  · obtain ⟨j,n⟩ := pred
    obtain ⟨x,o,t',a'⟩ := l.2.2.1 _ (.inl (m.down l.1 n.1))
    exact (d j n _ _ _ a').kp_unique H (c j n _ _ _ ((old _ n.1 _ _ _).mp a'))
  apply H.ext
  intro x
  rw [h ⟨empty,pred⟩ x,y ⟨empty,pred⟩ x]
  constructor
  · rintro ⟨j,m,b,w,s,z,g⟩
    exact ⟨j,m,b,w,s,(old _ m _ _ _).mp z,g⟩
  rintro ⟨j,m,b,w,s,z,g⟩
  exact ⟨j,m,b,w,s,(old _ m _ _ _).mpr z,g⟩

variable [Nonempty U]

theorem kp_next_row (H : GapStudy.Separation.Core V) (l : Runs V η g z) (r : Runs V θ k u)
    (p : Row V g i a v t) (q : Row V k i b w s)
    (old : ∀ j, Mem V j i → Same V g k j) : a = b ∧ v = w ∧ t = s := by
  obtain rfl := kp_next_level H l r p q old
  exact ⟨rfl,Truth.kp_row_unique H (l.2.2.2.1 _ _ _ _ p).2.2.1
    (r.2.2.2.1 _ _ _ _ q).2.2.1⟩

theorem kp_no_missing_step (H : GapStudy.Separation.Core V) (l : Runs V η g z) (r : Runs V θ k u)
    (m : Through V η i) (n : Through V θ i)
    (old : ∀ j, Mem V j i → ¬ Missing V g k j) : ¬ Missing V g k i := by
  rintro ⟨y,p,bad,e⟩
  obtain ⟨j,x,d,f,_,h⟩ := l.2.1 _ p
  obtain rfl := h.key e
  obtain ⟨b,w,s,q⟩ := r.2.2.1 _ n
  obtain ⟨rfl,rfl,rfl⟩ := kp_next_row H l r (i := i) ⟨y,p,h⟩ q (fun j a =>
    same_of_not_missing l r (.inl (m.down l.1 a)) (old j a))
  obtain ⟨y',p',h'⟩ := q
  exact bad (h'.kp_same H h ▸ p')

theorem kp_no_missing (H : GapStudy.Separation.Core V) (l : Runs V η g z) (r : Runs V θ k u)
    (m : Through V η i) (n : Through V θ i) : ¬ Missing V g k i := by
  have b : BoundedDef.Def V {id} (fun x => Through V η x → Through V θ x → ¬Missing V g k x) := by
    unfold Through Missing Points
    kp_form
  have f := H.kp.induction (FO.small b) fun x ih e p =>
    kp_no_missing_step H l r e p fun a d =>
      ih _ d (.inl (e.down l.1 d)) (.inl (p.down r.1 d))
  exact f i m n

/-- The levels, valuation domains and full truth sets agree throughout
the common initial segment of any two internal histories. -/
theorem kp_coherent (H : GapStudy.Separation.Core V) (l : Runs V η g z) (r : Runs V θ k u)
    (m : Through V η i) (n : Through V θ i) : Same V g k i :=
  same_of_not_missing l r m (kp_no_missing H l r m n)

theorem kp_extend (H : GapStudy.Separation.Core V) (l : Runs V η g z) (r : Runs V θ k u)
    (e : Through V θ η) (x : U) (m : Mem V x g) : Mem V x k := by
  obtain ⟨i,a,v,t,p,d⟩ := l.2.1 _ m
  exact Classical.byContradiction fun b =>
    kp_no_missing H l r p (e.trans r.1 p) ⟨x,m,b,d.points⟩

theorem kp_unique (H : GapStudy.Separation.Core V) (l : Runs V η g z) (r : Runs V η k u) :
    g = k ∧ z = u := by
  have e : Through V η η := .inr rfl
  obtain rfl := H.ext _ _ fun x => ⟨kp_extend H l r e x,kp_extend H r l e x⟩
  obtain ⟨v,t,p⟩ := l.2.2.2.2
  obtain ⟨w,s,q⟩ := r.2.2.2.2
  exact ⟨rfl,((l.2.2.2.1 _ _ _ _ p).2.1 _ w s q).1.symm⟩

#print axioms kp_coherent
#print axioms kp_unique

end History
end OmegaY.PTO.Gap.Thin.Levels
