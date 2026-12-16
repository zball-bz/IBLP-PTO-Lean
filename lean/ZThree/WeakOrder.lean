import ZThree.ProjectionSurvey

/-! Every partial enumeration produced inside the interpretation
yields a real of that interpretation coding the weak comparison of
the numerical inputs, including equality. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
open OmegaY.PTO.Gap.SetTree (pair_inj)
variable {M : Model} {D : Basis M} [Adequate D]
    {S : Space D} {g : Obj D} {i j : M.N} {x y : M.R}

theorem realize_trace {P : Obj D → Prop} (h : Predicate .all P) :
    ∃ a, domainReal D a ∧ ∀ i, M.lower i a ↔ P (natObj D i) := by
  obtain ⟨u,_,w⟩ := h.sep (a:=omegaObj D) trivial
  obtain ⟨r,t⟩ := extract u
  exact ⟨r,⟨u,fun _ m => ((w _).mp m).1,fun _ => (t _).symm⟩,
    fun i => (t i).trans ((w _).trans (and_iff_right (nat_mem _ _)))⟩

theorem code_pair {R : Obj D → Obj D → Prop} (d : Link .all R) :
    ∃ a, domainReal D a ∧ ∀ i j, Height.Bit D.B a i j ↔ R (natObj D i) (natObj D j) := by
  let P := fun z => ∃ x, Here x ∧ ∃ y, Here y ∧ pack x y z ∧ R x y
  have p : Predicate .all P := by
    intro X τ z h
    refine exMember (constant (omegaObj D)) ?_
    intro Y υ π m x k
    refine exMember (constant (omegaObj D)) ?_
    intro Z κ ρ n y l
    exact (pack_def (num_all _) (n.mark k) l ((m.trans n).mark h)).and (d (n.mark k) l)
  obtain ⟨a,t,q⟩ := realize_trace p
  refine ⟨a,t,fun i j => (q _).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,m,y,k,v,w⟩
    obtain ⟨b,rfl⟩ := (numbers _).mp m
    obtain ⟨c,rfl⟩ := (numbers _).mp k
    obtain ⟨rfl,rfl⟩ := pair_inj D.B.ar ((pack_eq _ _ _ _).mp v)
    exact w
  exact fun e => ⟨_,nat_mem _ _,_,nat_mem _ _,(pack_eq _ _ _ _).mpr rfl,e⟩

def readLe (g a i j : Obj D) :=
  ∃ x, mem x a ∧ mem (pair i x) g ∧
  ∃ y, mem y a ∧ mem (pair j y) g ∧ (mem x y ∨ x=y)

theorem read_le_def (g a : Obj D) : Link .all (readLe g a) := by
  intro X τ i j p q
  refine exMember (constant a) ?_
  intro Y υ π m x t
  refine ((constant g).entry (m.mark p) t).and (exMember (constant a) ?_)
  intro Z κ ρ n y u
  exact ((constant g).entry ((m.trans n).mark q) u).and
    (((n.mark t).mem u).or ((n.mark t).eq u))

theorem compare_iff (h : Onto (omegaObj D) (ordinal S) g)
    (p : readsPoint S g i x) (q : readsPoint S g j y) :
    readLe g (ordinal S) (natObj D i) (natObj D j) ↔ S.h.lt x y ∨ x=y := by
  have a := ordinal_lt.mpr (at_lt p.1)
  have b := ordinal_lt.mpr (at_lt q.1)
  have t : mem (ordinal (S.atPoint x)) (ordinal (S.atPoint y)) ↔ S.h.lt x y :=
    ordinal_lt.trans (at_lt_at p.1 q.1)
  have e : ordinal (S.atPoint x)=ordinal (S.atPoint y) ↔ x=y :=
    ⟨fun l => Height.cut_injective p.1 q.1 (ordinal_eq.mp l),fun l => by rw [l]⟩
  constructor
  · rintro ⟨v,d,l,w,k,m,u⟩
    obtain rfl := h.2 _ (nat_mem _ _) _ d _ a l p.2
    obtain rfl := h.2 _ (nat_mem _ _) _ k _ b m q.2
    exact (or_congr t e).mp u
  intro u
  exact ⟨_,a,p.2,_,b,q.2,(or_congr t e).mpr u⟩

theorem survey (h : Onto (omegaObj D) (ordinal S) g) :
    ∃ a, domainReal D a ∧ Height.Survey S.h (readsPoint S g) a := by
  obtain ⟨a,d,w⟩ := code_pair (read_le_def g (ordinal S))
  refine ⟨a,d,⟨enumerates h,?_,fun _ _ _ _ p q => (w _ _).trans (compare_iff h p q)⟩⟩
  intro i
  rw [w]
  constructor
  · rintro ⟨v,m,l,_⟩
    obtain ⟨x,p,rfl⟩ := (trace _ _).mp m
    exact ⟨_,p,l⟩
  rintro ⟨x,p⟩
  exact (compare_iff h p p).mpr (.inr rfl)

#print axioms survey
end GapStudy.ThreeSort.Local.Obj
