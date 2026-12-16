import ZThree.Production

/-! The rows of a single creation stage form an internally
well-ordered stratum strictly above all earlier names. We retain
the least request for each new extension, and prove that every
request has a representative, possibly in the earlier domain. -/
namespace GapStudy.ThreeSort.Local.Production
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {S T : View M}
    {i x y z a b u : M.R}

structure Stratum (B : Alphabet M) (S U : View M) : Prop where
  away : ∀ x, S.has x → ¬ U.has x
  support : ∀ x, U.has x → B.C x
  bound : ∀ x y, U.mem x y → S.has x ∧ U.has y
  above : ∀ x y, S.has x → U.has y → U.lt x y
  limited : ∀ x y, U.lt x y → (S.has x ∨ U.has x) ∧ U.has y
  linear : Linear M U.has U.lt
  wf : InternalWF M U.has U.lt
  ext : ∀ x y, U.has x → U.has y → EqualRow U U x y → x=y
  fresh : ∀ x y, S.has x → U.has y → ¬ EqualRow S U x y

theorem tag_pair (p : Fresh S T a) (B : Alphabet M) (i : M.R) :
    Tag B S T i (B.pair i a) a := ⟨rfl,p⟩

theorem representative (h : Ready B S T) (t : View.Defined T)
    (l : T.has x) (i : M.R) :
    (∃ y, S.has y ∧ EqualRow S T y x) ∨
    (∃ y, (Added B S T i).has y ∧ EqualRow (Added B S T i) T y x) := by
  by_cases w : ∃ y, S.has y ∧ EqualRow S T y x
  · exact .inl w
  have s : Simple (realCtx M) (fun y => EqualRow T T y x) :=
    equal_def (t.const _) (t.const _) (realId _) (Term.const _)
  obtain ⟨F,p⟩ := s.realizeR B.low
  obtain ⟨z,d,u,k⟩ := h.wf F ⟨x,l,(p x).mpr (fun _ => Iff.rfl)⟩
  have e := (p z).mp u
  have a : Fresh S T z :=
    ⟨d,fun y c b => w ⟨y,c,fun v => (b v).trans (e v)⟩,
      fun y c b q => k _ c b ((p y).mpr fun v => (q v).trans (e v))⟩
  have f := tag_pair a B i
  exact .inr ⟨_,⟨_,f⟩,fun v => (tag_mem f).trans (e v)⟩

theorem tag_order_of_new (a : Tag B S T i x z) (b : Tag B S T i y u)
    (disjoint : ∀ x, S.has x → ¬ (Added B S T i).has x) :
    (Added B S T i).lt x y ↔ T.lt z u := by
  rw [tag_order b]
  refine ⟨?_,fun p => .inr ⟨z,a,p⟩⟩
  rintro (p|⟨v,k,l⟩)
  · exact (disjoint _ p ⟨_,a⟩).elim
  exact (tag_unique k a).2 ▸ l

theorem stratum (h : Ready B S T) (t : View.Defined T) (s : View.Defined S)
    (c : B.C i) (d : ∀ x, S.has x → ¬ (Added B S T i).has x) :
    Stratum B S (Added B S T i) := by
  constructor
  · exact d
  · rintro x ⟨b,e,l⟩
    exact e ▸ B.c_pair c (h.support b l.1)
  · rintro x y ⟨b,e,q⟩
    exact ⟨(h.bound _ _ q).1,b,e⟩
  · rintro x y u ⟨b,f⟩
    exact ⟨b,f,.inl u⟩
  · rintro x y ⟨b,p,q⟩
    refine ⟨?_,b,p⟩
    exact q.imp_right fun ⟨z,u,_⟩ => ⟨z,u⟩
  · constructor
    · rintro _ ⟨b,q⟩
      exact fun a => h.linear.irrefl b q.2.1 ((tag_order_of_new q q d).mp a)
    · rintro _ _ _ ⟨b,p⟩ ⟨c,q⟩ ⟨e,l⟩ a z
      exact (tag_order_of_new p l d).mpr
        (h.linear.trans _ _ _ p.2.1 q.2.1 l.2.1 ((tag_order_of_new p q d).mp a)
          ((tag_order_of_new q l d).mp z))
    · rintro x y ⟨a,p⟩ ⟨b,q⟩
      rcases h.linear.tri _ _ p.2.1 q.2.1 with m|rfl|m
      · exact .inl ((tag_order_of_new p q d).mpr m)
      · exact .inr (.inl (p.1.symm.trans q.1))
      exact .inr (.inr ((tag_order_of_new q p d).mpr m))
  · rintro F ⟨x,⟨b,rfl,l⟩,v⟩
    have p : Simple (realCtx M) (fun z => Fresh S T z ∧ M.upper (B.pair i z) F) :=
      (fresh_def (s.const _) (t.const _) (realId M)).and
        (((Real.const i).pair B (real (realId M))).elem (Term.const F))
    obtain ⟨G,u⟩ := p.realizeR B.low
    obtain ⟨a,_,m,k⟩ := h.wf G ⟨b,l.1,(u b).mpr ⟨l,v⟩⟩
    obtain ⟨q,b⟩ := (u a).mp m
    refine ⟨_,⟨_,tag_pair q B i⟩,b,?_⟩
    rintro y ⟨w,f⟩ j r
    exact k w f.2.1 ((tag_order_of_new f (tag_pair q B i) d).mp j)
      ((u w).mpr ⟨f.2,f.1.symm ▸ r⟩)
  · rintro x y ⟨a,p⟩ ⟨b,q⟩ e
    have l : EqualRow T T a b := fun z =>
      (tag_mem p).symm.trans ((e z).trans (tag_mem q))
    obtain rfl := fresh_unique h p.2 q.2 l
    exact p.1.symm.trans q.1
  rintro x y a ⟨b,q⟩ e
  exact q.2.2.1 x a fun z => (e z).trans (tag_mem q)

#print axioms representative
#print axioms stratum
end GapStudy.ThreeSort.Local.Production
