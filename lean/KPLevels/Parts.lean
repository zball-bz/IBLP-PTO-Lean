/- Adapted from OneYTruth/Gap/{PartialTruth,PartialAbsolute}.lean, Phyrion1343/WO-PTO-Lean
   b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0, see
   ../LICENSE-WO-PTO-Lean. Here only KP and its natural number
   object are used. No HeadData structure is assumed. -/

import KPLevels.Deep

namespace OmegaY.PTO.Gap.Thin.Truth
open OneY.PairPTO.ACA.Second Reduct Formula Function Parse
open Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {a d f n p v t s b i j x y z g c u r : U}

open GapStudy.Separation BoundedDef
theorem Common.kp_good (h : Common V b c r) (H : GapStudy.Separation.Core V) (l : Good V b f)
    (k : Good V c f) : Good V r f := by
  obtain ⟨n,p,u,v⟩ := l
  refine ⟨n,p,u,?_⟩
  rcases v with e|⟨e,m,a⟩|⟨e,i,j,q,⟨mi,ai⟩,mj,aj⟩|⟨e,z,s,m,a⟩
  · exact .inl e
  · have v : Child V c n p := k.kp_args H e
    exact .inr (.inl ⟨e,(h _).mpr ⟨m,v.1⟩,a⟩)
  · have v : Fork V c n p := k.kp_args H e
    obtain ⟨x,y,w,l,r⟩ := v
    obtain ⟨rfl,rfl⟩ := q.injective w
    exact .inr (.inr (.inl ⟨e,i,j,q,⟨(h _).mpr ⟨mi,l.1⟩,ai⟩,(h _).mpr ⟨mj,r.1⟩,aj⟩))
  have v : Quant V c n p := k.kp_args H e
  obtain ⟨_,_,m',_⟩ := v
  exact .inr (.inr (.inr ⟨e,z,s,(h _).mpr ⟨m,m'⟩,a⟩))

variable [Nonempty U]
theorem Part.kp_agree (H : GapStudy.Separation.Core V) (h : Part V a d b t) (k : Part V a d c s)
    (l : Mem V f b) (e : Mem V f c) : Agree V d t s f := by
  obtain ⟨r,y⟩ := H.kp.separate b (Def.mem ident (.const c))
  have y0 : Common V b c r := y
  have q : Def V {id} (fun x => Mem V x r → Agree V d t s x) := by
    unfold Agree;kp_form
  refine H.descend q ?_ _ ((y _).mpr ⟨l,e⟩)
  intro x j v m
  have four (u) (a : Mem V u r) (z : Parse.Descent.Path V 4 x u) : Agree V d t s u := j _ z a
  have six (u) (a : Mem V u r) (z : Parse.Descent.Path V 6 x u) : Agree V d t s u := v _ z a
  obtain ⟨u,w⟩ := (y _).mp m
  have g := y0.kp_good H (h.1 _ u) (k.1 _ w)
  intro v mv
  constructor
  · intro z
    obtain ⟨n,j⟩ := (h.admits z).2
    exact (k.2.2 _ _ _ w j).mpr (Eval.kp_move H g mv four six ((h.2.2 _ _ _ u j).mp z))
  intro z
  obtain ⟨n,j⟩ := (k.admits z).2
  exact (h.2.2 _ _ _ u j).mpr (Eval.kp_move H g mv (fun x l e => (four x l e).rev)
    (fun x l e => (six x l e).rev) ((k.2.2 _ _ _ w j).mp z))

omit [Nonempty U] in
theorem Part.kp_transfer (H : GapStudy.Separation.Core V) (h : Part V a d b t)
    (same : ∀ x, Mem V x b → Agree V d t s x) (l : Mem V f b) :
    CorrectOn V a d s f := by
  intro v n m
  have g := h.1 _ l
  rw [←same f l v m.1,h.2.2 f v n l m]
  exact ⟨Eval.kp_move H g m.1 (fun u l _ => same u l) (fun u l _ => same u l),
    Eval.kp_move H g m.1 (fun u l _ => (same u l).rev) (fun u l _ => (same u l).rev)⟩

theorem Part.kp_union_agree (H : GapStudy.Separation.Core V) (h : Part V a d b t) (k : Part V a d c s)
    (u : Union V t s r) (l : Mem V f b) : Agree V d t r f := by
  intro v m
  rw [u.entry]
  exact ⟨.inl,fun j => j.elim id (fun e => (h.kp_agree H k l (k.admits e).1 v m).mpr e)⟩

theorem Part.kp_merge (H : GapStudy.Separation.Core V) (h : Part V a d b t) (k : Part V a d c s)
    (l : Union V b c g) (v : Union V t s r) : Part V a d g r := by
  have left := fun x (m : Mem V x b) => (l x).mpr (.inl m)
  have right := fun x (m : Mem V x c) => (l x).mpr (.inr m)
  refine ⟨fun x m => ((l x).mp m).elim (fun y => (h.1 _ y).mono left)
    (fun y => (k.1 _ y).mono right),?_,?_⟩
  · intro z m
    rcases (v _).mp m with m|m
    · obtain ⟨f,w,n,p,e,d⟩ := h.2.1 _ m
      exact ⟨_,_,_,p,left _ e,d⟩
    obtain ⟨f,w,n,p,e,d⟩ := k.2.1 _ m
    exact ⟨_,_,_,p,right _ e,d⟩
  intro f w n m p
  rcases (l _).mp m with m|m
  · exact h.kp_transfer H (fun _ x => h.kp_union_agree H k v x) m w n p
  exact k.kp_transfer H (fun _ x => k.kp_union_agree H h v.rev x) m w n p

omit [Nonempty U] in
theorem Grow.kp_entry (H : GapStudy.Separation.Core V) (h : Grow V a d f t s)
    (p : ValidAt V d x y n) :
    Graph.Entry V s x y ↔ Graph.Entry V t x y ∨ x = f ∧ Eval V a d t f y n := by
  constructor
  · rintro ⟨z,m,q⟩
    rcases (h _).mp m with u|⟨v,b,t',c,e⟩
    · exact .inl ⟨z,u,q⟩
    obtain ⟨rfl,rfl⟩ := q.injective t'
    obtain rfl := H.same_length p.2.1 c.2.1
    exact .inr ⟨rfl,e⟩
  rintro (⟨z,m,q⟩|⟨rfl,e⟩)
  · exact ⟨z,(h _).mpr (.inl m),q⟩
  let z := H.kp.facts.pair x y
  have l := H.kp.facts.pair_spec x y
  exact ⟨z,(h _).mpr (.inr ⟨y,n,l,p,e⟩),l⟩

omit [Nonempty U] in
theorem Part.kp_grow (H : GapStudy.Separation.Core V) (h : Part V a d b t)
    (no : ¬Mem V f b) (good : Good V b f) (k : Add V b c f)
    (u : Grow V a d f t s) : Part V a d c s := by
  have same (x : U) (m : Mem V x b) := u.agree (x := x) (fun q => no (q ▸ m))
  have sub (x : U) (m : Mem V x b) := (k _).mpr (.inl m)
  refine ⟨?_,?_,?_⟩
  · intro z m
    rcases (k _).mp m with r|rfl
    · exact (h.1 _ r).mono sub
    exact good.mono sub
  · intro z m
    rcases (u _).mp m with r|⟨v,n,p,e,_⟩
    · obtain ⟨x,v,n,p,q,l⟩ := h.2.1 _ r
      exact ⟨x,v,n,p,sub _ q,l⟩
    exact ⟨f,v,n,p,(k _).mpr (.inr rfl),e⟩
  intro x v n m q
  rcases (k _).mp m with r|rfl
  · exact h.kp_transfer H same r _ _ q
  have old : ¬Graph.Entry V t x v := fun l => no (h.admits l).1
  rw [u.kp_entry H q,or_iff_right old,and_iff_right rfl]
  exact ⟨Eval.kp_move H good q.1 (fun _ l _ => same _ l) (fun _ l _ => same _ l),
    Eval.kp_move H good q.1 (fun _ l _ => (same _ l).rev) (fun _ l _ => (same _ l).rev)⟩

theorem Joined.kp_agree (H : GapStudy.Separation.Core V) (z : Joined V a d r u)
    (mb : Mem V b r) (mt : Mem V t r) (h : Part V a d b t)
    (m : Mem V f b) : Agree V d t u f := by
  intro v q
  constructor
  · rintro ⟨x,l,p⟩
    exact ⟨x,(z _).mpr ⟨b,t,mb,mt,l,h⟩,p⟩
  rintro ⟨x,l,p⟩
  obtain ⟨c,s,_,_,g,k⟩ := (z _).mp l
  have n : Graph.Entry V s f v := ⟨x,g,p⟩
  exact (h.kp_agree H k m (k.admits n).1 v q).mpr n

theorem Joined.kp_row (H : GapStudy.Separation.Core V) (z : Joined V a d r u)
    (dom : Val.Domain V a d) (all : ∀ f n, Well V f n → Supplied V a d r f) :
    RowTest V a d u := by
  refine ⟨dom,?_,?_⟩
  · intro x l
    obtain ⟨b,t,_,_,g,h⟩ := (z _).mp l
    obtain ⟨f,v,n,p,q,m,d',e⟩ := h.2.1 _ g
    exact ⟨f,v,n,p,m,d',e,b,q,h.1⟩
  intro f v n m
  obtain ⟨b,t,mb,mt,q,h⟩ := all _ _ m.2.2
  exact h.kp_transfer H (fun _ p => z.kp_agree H mb mt h p) q _ _ ⟨m.1,m.2.1,m.2.2.1⟩

#print axioms Part.kp_agree
#print axioms Part.kp_merge
#print axioms Part.kp_grow
#print axioms Joined.kp_row
end OmegaY.PTO.Gap.Thin.Truth

namespace OmegaY.PTO.Gap.Thin.Parse.Passage
open Reduct Truth

variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  (B : Passage V T) {b d f n p v z : U} {m x y : W}
open GapStudy.Separation
theorem kp_part (G : GapStudy.Separation.Core T) (a d b t : U) :
    Truth.Part V a d b t ↔ Truth.Part T (B.e a) (B.e d) (B.e b) (B.e t) := by
  apply and_congr (B.tree _)
  constructor
  · rintro ⟨c,h⟩
    constructor
    · intro z m
      obtain ⟨z,rfl⟩ := B.down _ _ m
      obtain ⟨f,v,n,p,q,u⟩ := c _ ((B.mem _ _).mpr m)
      exact ⟨_,_,_,(B.pair _ _ _).mp p,(B.mem _ _).mp q,(B.validAt _ _ _ _).mp u⟩
    intro f v n m p
    obtain ⟨f,rfl⟩ := B.down _ _ m
    obtain ⟨v,n,rfl,rfl,u⟩ := B.valid_preimage p
    exact (B.entry _ _ _).symm.trans
      ((h _ _ _ ((B.mem _ _).mpr m) u).trans (B.kp_eval G _ _ _ _ _ _))
  rintro ⟨c,h⟩
  constructor
  · intro z m
    obtain ⟨f,v,n,p,q,u⟩ := c _ ((B.mem _ _).mp m)
    obtain ⟨f,rfl⟩ := B.down _ _ q
    obtain ⟨v,n,rfl,rfl,w⟩ := B.valid_preimage u
    exact ⟨_,_,_,(B.pair _ _ _).mpr p,(B.mem _ _).mpr q,w⟩
  intro f v n m p
  exact (B.entry _ _ _).trans ((h _ _ _ ((B.mem _ _).mp m)
    ((B.validAt _ _ _ _).mp p)).trans (B.kp_eval G _ _ _ _ _ _).symm)

theorem kp_growth (G : GapStudy.Separation.Core T) (a d f t z : U) :
    (Mem V z t ∨ ∃ v n, Graph.Pair V z f v ∧ ValidAt V d f v n ∧ Eval V a d t f v n) ↔
    (Mem T (B.e z) (B.e t) ∨ ∃ v n, Graph.Pair T (B.e z) (B.e f) v ∧
      ValidAt T (B.e d) (B.e f) v n ∧ Eval T (B.e a) (B.e d) (B.e t) (B.e f) v n) := by
  apply or_congr (B.mem _ _)
  constructor
  · rintro ⟨v,n,p,q,u⟩
    exact ⟨_,_,(B.pair _ _ _).mp p,(B.validAt _ _ _ _).mp q,(B.kp_eval G _ _ _ _ _ _).mp u⟩
  rintro ⟨v,n,p,q,u⟩
  obtain ⟨v,n,rfl,rfl,w⟩ := B.valid_preimage q
  exact ⟨_,_,(B.pair _ _ _).mpr p,w,(B.kp_eval G _ _ _ _ _ _).mpr u⟩

#print axioms kp_part
#print axioms kp_growth
end OmegaY.PTO.Gap.Thin.Parse.Passage
