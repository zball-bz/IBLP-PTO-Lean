/- Adapted from OneYTruth/Gap/HistorySlice.lean, Phyrion1343/WO-PTO-Lean
   b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0, see
   ../LICENSE-WO-PTO-Lean. Here only KP and its natural number
   object are used. No HeadData structure is assumed. -/

import KPLevels.Definable

namespace OmegaY.PTO.Gap.Thin.Levels
open OneY.PairPTO.ACA.Second Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {η θ g k a b v w t s i j z u : U}

namespace History
open GapStudy.Separation
variable [Nonempty U]
theorem Pool.kp_same (H : GapStudy.Separation.Core V) {p : U} (h : Pool V p i g)
    (m : Mem V j i) (l : Mem V k p) (r : Runs V j k a) (e : Through V j z) :
    Same V k g z := by
  intro x d f
  constructor
  · rintro ⟨y,u,q⟩
    exact ⟨y,(h _).mpr ⟨j,k,a,m,l,r,u⟩,q⟩
  rintro ⟨y,u,q⟩
  obtain ⟨j',k',a',_,_,r',b⟩ := (h _).mp u
  have t : Row V k' z x d f := ⟨y,b,q⟩
  exact (kp_coherent H r' r (r'.2.2.2.1 _ _ _ _ t).1 e _ _ _).mp t

theorem Pool.kp_past (H : GapStudy.Separation.Core V) {p : U} (o : Head.Ord V i)
    (h : Pool V p i g) (supply : Supply V p i) : Past V i g := by
  refine ⟨fun _ => h.clean o,?_,?_⟩
  · intro j m
    obtain ⟨k,x,l,r⟩ := supply _ m
    obtain ⟨v,t,q⟩ := r.2.2.2.2
    exact ⟨x,v,t,(h.kp_same H m l r (.inr rfl) _ _ _).mp q⟩
  rintro j x d f ⟨y,m,q⟩
  obtain ⟨j',k,a,n,l,r,b⟩ := (h _).mp m
  have t := r.2.2.2.1 _ _ _ _ ⟨y,b,q⟩
  exact check_move t (Through.trans o (.inl n) t.1)
    (fun _ e => h.kp_same H n l r (t.1.trans r.1 e))

omit [Nonempty U] in
theorem Add.kp_same (H : GapStudy.Separation.Core V) (m : Add V g k z)
    (q : Triple V z i a v t) (n : Mem V j i) : Same V g k j := by
  intro b w s
  rw [m.rows q]
  symm
  exact or_iff_left (fun h => H.kp.no_self i (h.1 ▸ n))

omit [Nonempty U] in
theorem Past.kp_append (H : GapStudy.Separation.Core V) (o : Head.Ord V i) (h : Past V i g)
    (f : Fresh V i g a v t) (m : Add V g k z) (q : Triple V z i a v t) :
    Runs V i k a := by
  have top : Row V k i a v t := (m.rows q).mpr (.inr ⟨rfl,rfl,rfl,rfl⟩)
  refine ⟨o,?_,?_,?_,v,t,top⟩
  · intro x p
    rcases (m _).mp p with p|rfl
    · obtain ⟨j,b,w,s,n,e⟩ := h.1 _ p
      exact ⟨j,b,w,s,.inl n,e⟩
    exact ⟨i,a,v,t,.inr rfl,q⟩
  · rintro j (n|rfl)
    · obtain ⟨b,w,s,p⟩ := h.2.1 _ n
      exact ⟨b,w,s,(m.rows q).mpr (.inl p)⟩
    exact ⟨_,_,_,top⟩
  intro j b w s r
  rcases (m.rows q).mp r with r|⟨rfl,rfl,rfl,rfl⟩
  · have n := h.below r
    exact check_move (h.2.2 _ _ _ _ r) (.inl n)
      (fun _ e => m.kp_same H q (e.elim (o.1 _ n _) (fun t => t.symm ▸ n)))
  refine ⟨.inr rfl,?_,f.1,f.2.1,?_,?_⟩
  · intro x d p r'
    rcases (m.rows q).mp r' with r'|r'
    · exact (H.kp.no_self _ (h.below r')).elim
    exact r'.2
  · intro c x
    rw [f.2.2.1 c x]
    constructor
    · rintro ⟨l,n,b,w,s,e,y⟩
      exact ⟨l,n,b,w,s,(m.kp_same H q n _ _ _).mp e,y⟩
    rintro ⟨l,n,b,w,s,e,y⟩
    exact ⟨l,n,b,w,s,(m.kp_same H q n _ _ _).mpr e,y⟩
  exact fun _ p _ _ _ e => f.2.2.2 _ p _ _ _ ((m.kp_same H q p.1 _ _ _).mpr e)

omit [Nonempty U] in
theorem Past.kp_finish (H : GapStudy.Separation.Core V) (o : Head.Ord V i) (h : Past V i g)
    (f : Fresh V i g a v t) : ∃ k, Runs V i k a := by
  let n := H.kp.facts.pair v t
  let m := H.kp.facts.pair a n
  let z := H.kp.facts.pair i m
  have r : Triple V z i a v t := ⟨m,n,H.kp.facts.pair_spec _ _,H.kp.facts.pair_spec _ _,
    H.kp.facts.pair_spec _ _⟩
  obtain ⟨k,u⟩ := H.kp.adjoin g z
  exact ⟨k,h.kp_append H o f u r⟩

#print axioms Pool.kp_past
#print axioms Past.kp_finish
end History
end OmegaY.PTO.Gap.Thin.Levels
