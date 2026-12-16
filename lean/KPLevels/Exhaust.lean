import KPLevels.LeastOrFall

/-! Delete the least remaining point along any prescribed
ordinal. If the line on a subset of a never terminates before b,
the selected points define a set injection b into a. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

namespace Linear
variable [Nonempty U] {e : Linear V d r} (M : KP V)
include M

theorem fill (l : HasLeast V d r) (bad : ∃x, e.order.Bad x) (o : Head.Ord V a)
    (h : ∀i, Mem V i a → ∃x, e.order.Ranked x i) : ∃x, e.order.Ranked x a := by
  let C := e.order
  have k : Binary V (fun i x => C.Ranked x i) :=
    (GapStudy.Separation.ranked C M).read (Term.snd _ id) (ident.fst id)
  obtain ⟨s,q⟩ := M.image k (a:=a) h (fun _ _ _ _ p q => p.point M q)
  obtain ⟨b,u⟩ := M.separate d (Def.mem ident (.const s)).neg
  obtain ⟨x,m,n⟩ := bad
  have no : ¬Mem V x s := by
    intro f
    obtain ⟨i,_,w⟩ := (q _).mp f
    exact n ⟨i,w⟩
  obtain ⟨z,j,t,min⟩ := l b ⟨x,m,(u _).mpr ⟨m,no⟩⟩
  have v := ((u _).mp t).2
  have prev (y) : Mem V y s ↔ C.lt y z := by
    constructor
    · intro w
      obtain ⟨i,k,p⟩ := (q _).mp w
      rcases C.line p.1 j with f|rfl|g
      · exact f
      · exact (v w).elim
      obtain ⟨l,m,w⟩ := p.left g
      exact (v ((q _).mpr ⟨l,o.1 _ k _ m,w⟩)).elim
    intro p
    exact of_not_not fun a => min _ p.1 ((u _).mpr ⟨p.1,a⟩) p.2.2
  have seg : C.Segment s :=
    ⟨fun _ k => (C.domain ((prev _).mp k)).1,
     fun _ g _ w => (prev _).mpr (C.trans w ((prev _).mp g))⟩
  obtain ⟨a',g,_,y,w⟩ := Chain.assemble M seg (fun x k =>
    let ⟨i,_,m⟩ := (q _).mp k
    ⟨i,m⟩)
  have eq : a'=a := by
    apply M.facts.ext
    intro i
    rw [y]
    constructor
    · rintro ⟨t,k,p⟩
      obtain ⟨j,m,r⟩ := (q _).mp k
      exact r.unique M p ▸ m
    intro v
    obtain ⟨u,r⟩ := h _ v
    exact ⟨u,(q _).mpr ⟨i,v,r⟩,r⟩
  subst a'
  exact ⟨z,j,o,g,w (C.Pred z) (C.box z)
    (fun _ => (prev _).trans (and_iff_right_of_imp fun v => C.bound v).symm)⟩

theorem all_initials (l : HasLeast V d r) (bad : ∃x, e.order.Bad x) :
    ∀b, Head.Ord V b → ∃x, e.order.Ranked x b := by
  have h : FO V {id} (fun b => Head.Ord V b → ∃x, e.order.Ranked x b) :=
    (FO.small (check_Ord ident)).imp
      (E1.exists' (P:=fun b x => e.order.Ranked x b) M
        ((GapStudy.Separation.ranked e.order M).read (.snd _ _) (ident.fst id))).first
  exact M.induction h fun b ih o =>
    fill M l bad o fun i m => ih i m (PairLex.member_ord o m)

theorem exhaust (e : Linear V d r) (l : HasLeast V d r) (s : Sub V d a)
    (u : Head.Ord V a) (v : Head.Ord V b) (n : Larger V b a) : ∃t g, Rank V d r t g := by
  have k : e.order.Bounded a := ⟨u,s⟩
  by_cases bad : ∃x, e.order.Bad x
  · have test : Binary V (fun i x => e.order.Ranked x i) :=
      (GapStudy.Separation.ranked e.order M).read (Term.snd _ id) (ident.fst id)
    have f := all_initials M l bad
    exact (n (M.inject test (a:=b) (b:=a) (fun _ m => f _ (PairLex.member_ord v m))
      (fun _ _ _ _ p q => p.point M q) (fun _ _ _ p => s _ p.1)
      (fun _ _ _ _ _ p q => p.unique M q))).elim
  obtain ⟨t,g,h⟩ := Chain.all_good M k (fun x m => of_not_not fun p => bad ⟨x,m,p⟩)
  exact ⟨t,Linear.ranked M h⟩

end Linear

theorem KP.rank_below (M : KP V) [Nonempty U] (l : Constructible Truth.checks V)
    (n : Head.Omega V w) (u : Head.Ord V a) (v : Head.Ord V b) (h : Larger V b a) :
    Ranking V a w := by
  intro d r s e
  rcases M.least_or_fall l n d r with k|k
  · exact .inr (e.exhaust M k s u v h)
  exact .inl k

#print axioms Linear.exhaust
#print axioms KP.rank_below
end
end GapStudy.Separation
