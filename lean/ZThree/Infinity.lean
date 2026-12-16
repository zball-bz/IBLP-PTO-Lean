import ZThree.Birth

/-! Infinity and the natural numbers. The latter run over exactly
the possibly nonstandard number domain of the input structure. -/
namespace GapStudy.ThreeSort.Local
open Function OneY.PairPTO.ACA OmegaY.PTO.Gap.Thin
variable {M : Model} {B : Alphabet M} {D : Basis M} {S : Space D}
    {x y a : Obj D}
noncomputable section
namespace Axis
variable (A : Axis M) (d : A.Defined) (g : Good B A)

def height (d : A.Defined) (g : Good B A) : Height B :=
  (Height.make d.has d.lt g.support g.linear g.wf).choose

theorem height_has (x : M.R) : (A.height d g).has x ↔ A.has x :=
  (Height.make d.has d.lt g.support g.linear g.wf).choose_spec.1 x

theorem height_lt (x y : M.R) : (A.height d g).lt x y ↔ A.lt x y :=
  (Height.make d.has d.lt g.support g.linear g.wf).choose_spec.2 x y

end Axis
namespace Space
def counts (D : Basis M) : Space D :=
  ofHeight D ((Axis.naturals D.B).height (Axis.nat_def _) (Axis.nat_good _))

theorem counts_has (D : Basis M) (x : M.R) :
    (counts D).h.has x ↔ ∃ n, D.B.numeral n=x := Axis.height_has _ (Axis.nat_def D.B) (Axis.nat_good D.B) x

theorem counts_num (D : Basis M) (i : M.N) :
    (counts D).h.has (D.B.numeral i) := (counts_has _ _).mpr ⟨_,rfl⟩

theorem counts_lt (D : Basis M) (i j : M.N) :
    (counts D).h.lt (D.B.numeral i) (D.B.numeral j) ↔ M.pred lessIndex i j :=
  (Axis.height_lt _ (Axis.nat_def D.B) (Axis.nat_good D.B) _ _).trans (Axis.nat_order _)

end Space
namespace Obj
open Space
variable [Adequate D]
def omegaObj (D : Basis M) [Adequate D] := ordinal (counts D)
def natObj (D : Basis M) [Adequate D] (i : M.N) :=
  ordinal ((counts D).atPoint (D.B.numeral i))

theorem nat_ordinal (D : Basis M) [Adequate D] (i : M.N) : Ordinal (natObj D i) :=
  ordinal_ord _

theorem nat_lt (D : Basis M) [Adequate D] (i j : M.N) :
    mem (natObj D i) (natObj D j) ↔ M.pred lessIndex i j :=
  ordinal_lt.trans ((at_lt_at (counts_num _ _) (counts_num _ _)).trans (counts_lt D i j))

theorem nat_inj (D : Basis M) [Adequate D] : Injective (natObj D) :=
  fun i j e => D.B.numeral_inj
    (Height.cut_injective (counts_num D i) (counts_num D j) (ordinal_eq.mp e))

theorem numbers (x : Obj D) : mem x (omegaObj D) ↔ ∃ n, natObj D n=x := by
  rw [omegaObj,trace]
  constructor
  · rintro ⟨i,h,rfl⟩
    obtain ⟨n,rfl⟩ := (counts_has _ _).mp h
    exact ⟨_,rfl⟩
  rintro ⟨n,rfl⟩
  exact ⟨_,counts_num _ n,rfl⟩

theorem nat_mem (D : Basis M) [Adequate D] (n : M.N) : mem (natObj D n) (omegaObj D) :=
  (numbers _).mpr ⟨_,rfl⟩

theorem below_nat (x : Obj D) (n : M.N) :
    mem x (natObj D n) ↔ ∃ i, M.pred lessIndex i n ∧ natObj D i=x := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := (numbers _).mp ((ordinal_ord _).1 _ (nat_mem D n) _ h)
    exact ⟨_,(nat_lt _ _ _).mp h,rfl⟩
  rintro ⟨i,l,rfl⟩
  exact (nat_lt _ _ _).mpr l

theorem nat_zero (x : Obj D) : ¬mem x (natObj D D.B.zero) := by
  intro h
  obtain ⟨i,l,_⟩ := (below_nat _ _).mp h
  exact D.B.ar.zero _ l

theorem nat_succ (i : M.N) (x : Obj D) :
    mem x (natObj D (D.B.succ i)) ↔ mem x (natObj D i) ∨ x=natObj D i := by
  constructor
  · intro h
    obtain ⟨j,l,rfl⟩ := (below_nat _ _).mp h
    by_cases m : M.pred lessIndex j i
    · exact .inl ((nat_lt _ _ _).mpr m)
    exact .inr (congrArg _ (D.B.ar.linear.trichotomous j i m fun k =>
      (D.B.ar.succ _ _).mpr k l))
  rintro (m|rfl)
  · obtain ⟨j,l,rfl⟩ := (below_nat _ _).mp m
    exact (nat_lt _ _ _).mpr (D.B.ar.linear.trans _ _ _ l (D.B.ar.lt_succ i))
  exact (nat_lt _ _ _).mpr (D.B.ar.lt_succ _)

theorem infinity (D : Basis M) [Adequate D] : Head.Omega (relation D) (omegaObj D) := by
  constructor
  · refine ⟨⟨_,nat_mem _ _,nat_zero⟩,?_⟩
    intro x m
    obtain ⟨i,rfl⟩ := (numbers _).mp m
    exact ⟨_,nat_mem _ _,nat_succ _⟩
  intro a h x m
  by_contra b
  obtain ⟨z,l,w⟩ := regular (minus (omegaObj D) a) ⟨_,(mem_minus _ _ _).mpr ⟨m,b⟩⟩
  obtain ⟨u,q⟩ := (mem_minus _ _ _).mp l
  obtain ⟨i,rfl⟩ := (numbers _).mp u
  rcases D.B.ar.pred i with rfl|⟨j,rfl⟩
  · obtain ⟨t,v,d⟩ := h.1
    have e : t=natObj D D.B.zero := extensional fun z => iff_of_false (d _) (nat_zero z)
    exact q (e ▸ v)
  have c : mem (natObj D j) a := by
    by_contra n
    exact w _ ((nat_succ j _).mpr (.inr rfl)) ((mem_minus _ _ _).mpr ⟨nat_mem _ _,n⟩)
  obtain ⟨t,v,d⟩ := h.2 _ c
  have e : t=natObj D (D.B.succ j) :=
    extensional fun z => (d _).trans (nat_succ j z).symm
  exact q (e ▸ v)

end Obj
end
#print axioms Obj.infinity
#print axioms Obj.nat_lt
end GapStudy.ThreeSort.Local
