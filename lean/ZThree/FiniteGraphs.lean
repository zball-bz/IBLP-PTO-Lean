import ZThree.TraceReals

/-!
Internal finite iterations are witnessed by graphs already in the
numerical stage. The test has no unbounded quantifiers, even at
nonstandard lengths. The successor rule here is deliberately
nondeterministic; determinacy on the intended input is a later lemma.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {D : Basis M} [Adequate D] {U : Scope D}
    {X : Type} {τ : Input D X} {f g r a b : X → Obj D}
    {s t v w x y : Obj D} {i j : M.N}

theorem Mark.adjoins (p : Mark U τ f) (q : Mark U τ g) (h : Mark U τ r) :
    Fast U τ (fun w => r w=adj (f w) (g w)) := by
  have c : Fast U τ (fun w => ∀ z, Obj.mem z (f w) → Obj.mem z (r w)) := by
    refine allMember p ?_
    intro Y υ π m z t
    exact t.mem (m.mark h)
  have d : Fast U τ (fun w => ∀ z, Obj.mem z (r w) → Obj.mem z (f w) ∨ z=g w) := by
    refine allMember h ?_
    intro Y υ π m z t
    exact (t.mem (m.mark p)).or (t.eq (m.mark q))
  refine (c.and ((q.mem h).and d)).congr ?_
  intro w
  constructor
  · rintro ⟨i,j,u⟩
    exact extensional fun z => Iff.trans
      ⟨u _,fun e => e.elim (i _) (fun h => h.symm ▸ j)⟩ (mem_adj _ _ _).symm
  intro e
  rw [e]
  exact ⟨fun _ m => (mem_adj _ _ _).mpr (.inl m),(mem_adj _ _ _).mpr (.inr rfl),
    fun _ => (mem_adj _ _ _).mp⟩

theorem numeral_next (D : Basis M) [Adequate D] (i j : M.N) :
    natObj D j = adj (natObj D i) (natObj D i) ↔ D.B.succ i=j := by
  have e : natObj D (D.B.succ i)=adj (natObj D i) (natObj D i) :=
    extensional fun z => (nat_succ i z).trans (mem_adj _ _ _).symm
  rw [←e,(nat_inj D).eq_iff,eq_comm]

def Triple (U : Scope D) (P : Obj D → Obj D → Obj D → Prop) :=
  ∀ {X : Type} {τ : Input D X} {f g h}, Mark U τ f → Mark U τ g → Mark U τ h →
    Fast U τ (fun w => P (f w) (g w) (h w))

abbrev Here (a : Obj D) := mem a (omegaObj D)
def GoodIter (R : Obj D → Obj D → Obj D → Prop) (a b g : Obj D) :=
  ∀ i, Here i → ∀ y, Here y → mem (pair i y) g →
    (i=natObj D D.B.zero ∧ y=b) ∨ ∃ j, Here j ∧ ∃ z, Here z ∧
      i=adj j j ∧ mem (pair j z) g ∧ R a z y

def Iter (R : Obj D → Obj D → Obj D → Prop) (a b i y : Obj D) :=
  ∃ g, mem g (level (counts D)) ∧ GoodIter R a b g ∧ mem (pair i y) g

variable {R : Obj D → Obj D → Obj D → Prop}

structure Numerical (U : Scope D) : Prop where
  omega : U.has (omegaObj D)
  finite : U.has (level (counts D))

theorem Numerical.zero (n : Numerical U) : U.has (natObj D D.B.zero) :=
  Scope.down n.omega (nat_mem _ _)

theorem num_all (D : Basis M) [Adequate D] : Numerical (D:=D) .all := ⟨trivial,trivial⟩

theorem good_iter (n : Numerical U) (d : Triple U R)
    (p : Mark U τ a) (q : Mark U τ b) (h : Mark U τ g) :
    Fast U τ (fun w => GoodIter R (a w) (b w) (g w)) := by
  refine allMember (Mark.const n.omega) ?_
  intro Y υ π m i t
  refine allMember (Mark.const n.omega) ?_
  intro Z κ ρ l y u
  let k := m.trans l
  have i' := l.mark t
  refine ((k.mark h).entry i' u).imp
    (((i'.eq (Mark.const n.zero)).and (u.eq (k.mark q))).or (exMember (Mark.const n.omega) ?_))
  intro I ξ σ c j r
  refine exMember (Mark.const n.omega) ?_
  intro J ζ δ e z v
  let f := c.trans e
  have j' := e.mark r
  exact (j'.adjoins j' (f.mark i')).and
    ((((k.trans f).mark h).entry j' v).and (d ((k.trans f).mark p) v (f.mark u)))

theorem iter_def (n : Numerical U) (d : Triple U R)
    (p : Mark U τ a) (q : Mark U τ b) (h : Mark U τ f) (k : Mark U τ g) :
    Fast U τ (fun w => Iter R (a w) (b w) (f w) (g w)) := by
  refine exMember (Mark.const n.finite) ?_
  intro Y υ π m z t
  exact (good_iter n d (m.mark p) (m.mark q) t).and (t.entry (m.mark h) (m.mark k))

theorem Iter.start (p : Here t) : Iter R s t (natObj D D.B.zero) t := by
  let o := natObj D D.B.zero
  let l := counts_limit D
  have a : Inside (counts D) o := nat_inside _ _
  have b : Inside (counts D) t := ((mem_ordinal _ _).mp p).1
  refine ⟨adj o (pair o t),(mem_level _ _).mpr (in_adj l a (in_pair l a b)),?_,
    (mem_adj _ _ _).mpr (.inr rfl)⟩
  intro i _ y _ e
  rcases (mem_adj _ _ _).mp e with m|u
  · exact (nat_zero _ m).elim
  exact .inl (pair_injective u)

theorem Iter.advance (p : Iter R s t x y) (a : Here x) (b : Here y)
    (c : Here v) (d : Here w) (e : v=adj x x) (f : R s y w) : Iter R s t v w := by
  obtain ⟨g,m,h,l⟩ := p
  have k := counts_limit D
  have u : Inside (counts D) v := ((mem_ordinal _ _).mp c).1
  have z : Inside (counts D) w := ((mem_ordinal _ _).mp d).1
  refine ⟨adj g (pair v w),(mem_level _ _).mpr
    (in_adj k ((mem_level _ _).mp m) (in_pair k u z)),?_,(mem_adj _ _ _).mpr (.inr rfl)⟩
  intro i r j q t
  rcases (mem_adj _ _ _).mp t with j'|n
  · rcases h _ r _ q j' with t|⟨i',p,y',q',o,l',g'⟩
    · exact .inl t
    exact .inr ⟨_,p,_,q',o,(mem_adj _ _ _).mpr (.inl l'),g'⟩
  obtain ⟨rfl,rfl⟩ := pair_injective n
  exact .inr ⟨_,a,_,b,e,(mem_adj _ _ _).mpr (.inl l),f⟩

#print axioms iter_def
#print axioms Iter.advance
end GapStudy.ThreeSort.Local.Obj
