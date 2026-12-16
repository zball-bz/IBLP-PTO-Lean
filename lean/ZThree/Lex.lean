import ZThree.Axis

/-! Lexicographic products are represented inside the model. -/
namespace GapStudy.ThreeSort.Local.Axis
open OmegaY.PTO.Gap.SetTree (Term)
open Function
variable {M : Model} {B : Alphabet M} {X : Type} {Γ : Ctx M X}
    {x y z i j k : M.R} {S T : Axis M} {p q : X → Axis M}

def lex (B : Alphabet M) (A D : Axis M) : Axis M where
  has z := ∃ x y, B.pair x y = z ∧ A.has x ∧ D.has y
  lt u v := ∃ x y i j, B.pair x y = u ∧ B.pair i j = v ∧
    (A.lt x i ∨ x=i ∧ D.lt y j)

theorem lex_has (B : Alphabet M) (S T : Axis M) (x i : M.R) :
    (lex B S T).has (B.pair x i) ↔ S.has x ∧ T.has i := by
  constructor
  · rintro ⟨u,v,e,p⟩
    obtain ⟨rfl,rfl⟩ := B.pair_eq e
    exact p
  exact fun p => ⟨_,_,rfl,p⟩

theorem lex_lt (B : Alphabet M) (S T : Axis M) (x i y j : M.R) :
    (lex B S T).lt (B.pair x i) (B.pair y j) ↔ S.lt x y ∨ x=y ∧ T.lt i j := by
  constructor
  · rintro ⟨a,b,c,d,e,f,p⟩
    obtain ⟨rfl,rfl⟩ := B.pair_eq e
    obtain ⟨rfl,rfl⟩ := B.pair_eq f
    exact p
  exact fun p => ⟨_,_,_,_,rfl,rfl,p⟩

theorem lex_def (B : Alphabet M) (a : Visible Γ p) (b : Visible Γ q) :
    Visible Γ (fun x => lex B (p x) (q x)) := by
  constructor
  · constructor
    intro Y Δ π m z l
    refine exR ?_
    intro Z Θ ρ n x h
    refine exR ?_
    intro S Ξ σ r y t
    exact (B.pair_def (r.real h) t ((n.trans r).real l)).and
      ((a.has.test (m.trans (n.trans r)) (r.real h)).and (b.has.test (m.trans (n.trans r)) t))
  constructor
  intro Y Δ π m u v su sv
  refine exR ?_
  intro Z Θ ρ n x h
  refine exR ?_
  intro S Ξ σ r y t
  refine exR ?_
  intro T Λ τ l i s
  refine exR ?_
  intro U Φ ξ c j w
  let e := l.trans c
  let f := r.trans e
  let g := n.trans f
  let K := m.trans g
  have x' := f.real h
  have y' := e.real t
  have i' := c.real s
  exact (B.pair_def x' y' (g.real su)).and ((B.pair_def i' w (g.real sv)).and
    ((a.lt.test K x' i').or ((Simple.eqR x' i').and (b.lt.test K y' w))))

theorem defined_lex (B : Alphabet M) (a : Defined S) (b : Defined T) :
    Defined (lex B S T) :=
  (lex_def B (a.const (null M Unit)) (b.const _)).atIndex ()

theorem lex_linear (B : Alphabet M) (a : Linear M S.has S.lt) (b : Linear M T.has T.lt) :
    Linear M (lex B S T).has (lex B S T).lt := by
  constructor
  · rintro _ ⟨x,i,rfl,h,t⟩ p
    rcases (lex_lt _ _ _ _ _ _ _).mp p with m|m
    · exact a.irrefl _ h m
    exact b.irrefl _ t m.2
  · rintro _ _ _ ⟨x,i,rfl,h,t⟩ ⟨y,j,rfl,u,v⟩ ⟨z,k,rfl,l,n⟩ p q
    apply (lex_lt _ _ _ _ _ _ _).mpr
    rcases (lex_lt _ _ _ _ _ _ _).mp p with m|⟨rfl,m⟩ <;>
      rcases (lex_lt _ _ _ _ _ _ _).mp q with e|⟨rfl,e⟩
    · exact .inl (a.trans _ _ _ h u l m e)
    · exact .inl m
    · exact .inl e
    exact .inr ⟨rfl,b.trans _ _ _ t v n m e⟩
  rintro _ _ ⟨x,i,rfl,h,t⟩ ⟨y,j,rfl,u,v⟩
  rw [lex_lt,lex_lt]
  rcases a.tri _ _ h u with l|rfl|l
  · exact .inl (.inl l)
  · rcases b.tri _ _ t v with l|rfl|l
    · exact .inl (.inr ⟨rfl,l⟩)
    · exact .inr (.inl rfl)
    exact .inr (.inr (.inr ⟨rfl,l⟩))
  exact .inr (.inr (.inl l))

theorem lex_good (a : Good B S) (b : Good B T) (t : Defined T) :
    Good B (lex B S T) := by
  constructor
  · rintro _ ⟨x,y,rfl,p,q⟩
    exact B.c_pair (a.support _ p) (b.support _ q)
  · exact lex_linear _ a.linear b.linear
  rintro F ⟨_,⟨x,i,rfl,p,q⟩,v⟩
  obtain ⟨G,h⟩ := unary_family B.low
    (P:=fun x => ∃ y, T.has y ∧ M.upper (B.pair x y) F) (by
      intro X Γ r l
      refine exR ?_
      intro Y Δ π m z u
      exact (t.has u).and (((real (m.real l)).pair B (real u)).elem (Term.const F)))
  obtain ⟨y,k,d,l⟩ := a.wf G ⟨x,p,(h x).mpr ⟨i,q,v⟩⟩
  obtain ⟨j,u,e⟩ := (h y).mp d
  obtain ⟨H,w⟩ := unary_family B.low (P:=fun z => M.upper (B.pair y z) F)
    (fun r => ((Real.const _).pair B (real r)).elem (Term.const _))
  obtain ⟨z,g,m,f⟩ := b.wf H ⟨j,u,(w _).mpr e⟩
  refine ⟨_,⟨y,z,rfl,k,g⟩,(w z).mp m,?_⟩
  rintro _ ⟨a,i,rfl,b,c⟩ r n
  rcases (lex_lt _ _ _ _ _ _ _).mp r with o|⟨rfl,o⟩
  · exact l _ b o ((h _).mpr ⟨_,c,n⟩)
  exact f _ c o ((w _).mpr n)

#print axioms lex_def
#print axioms lex_good
end GapStudy.ThreeSort.Local.Axis
