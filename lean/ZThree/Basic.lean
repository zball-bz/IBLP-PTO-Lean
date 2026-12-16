import ZThree.FormulaSchema

/-! The basic upstream set theory on the interpreted object sort.
The proof includes the exact formula schemas, not only informal
readings of the finite set axioms. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
open OneY.PairPTO.ACA.Second Formula
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {κ : Obj D} {p : Formula} {r : ℕ}

noncomputable def omegaMember (n : Numerical W) : Member W := ⟨omegaObj D,n.omega⟩

omit [Adequate D] in
theorem inductive_iff (a : Member W) :
    Head.Inductive (partRelation W) a ↔ Head.Inductive (relation D) a.val := by
  constructor
  · rintro ⟨⟨i,h,k⟩,t⟩
    refine ⟨⟨_,h,fun x l => k ⟨x,Scope.down i.property l⟩ l⟩,?_⟩
    intro x m
    let c : Member W := ⟨x,Scope.down a.property m⟩
    obtain ⟨y,p,d⟩ := t c m
    refine ⟨_,p,fun z => ?_⟩
    by_cases u : W.has z
    · exact (d ⟨z,u⟩).trans (or_congr Iff.rfl Subtype.ext_iff)
    exact iff_of_false (fun l => u (Scope.down y.property l))
      (fun h => u (h.elim (Scope.down c.property) (fun e => e.symm ▸ c.property)))
  rintro ⟨⟨i,h,k⟩,t⟩
  refine ⟨⟨⟨i,Scope.down a.property h⟩,h,fun x => k x.val⟩,?_⟩
  intro x m
  obtain ⟨y,p,d⟩ := t _ m
  exact ⟨⟨y,Scope.down a.property p⟩,p,
    fun z => (d _).trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩

theorem omega_correct (n : Numerical W) : Head.Omega (partRelation W) (omegaMember n) :=
  ⟨(inductive_iff _).mpr (infinity D).1,
    fun _ h _ => (infinity D).2 _ ((inductive_iff _).mp h) _⟩

theorem Working.basic (h : Working W r κ) (d : Basic true p) :
    Valid (partRelation W) (fun _ => True) p := by
  intro σ ζ _
  cases d with
  | ext =>
    simp (disch:=decide) only [Thin.extensional,Formula.Real,real_imp,real_all,real_iffF,bel,
      update_self,update_of_ne]
    intro e
    refine Subtype.ext (extensional fun x => ?_)
    by_cases s : W.has x
    · exact e ⟨x,s⟩
    exact iff_of_false (fun m => s (Scope.down (σ 0).property m))
      (fun m => s (Scope.down (σ 1).property m))
  | empty =>
    simp (disch:=decide) only [emptyAx,Formula.Real,real_all,update_self,update_of_ne]
    exact ⟨⟨_,Scope.down h.numbers.omega (nat_mem D D.B.zero)⟩,fun x => nat_zero x.val⟩
  | pair =>
    simp (disch:=decide) only [pairAx,Formula.Real,real_all,real_iffF,real_alt,bel,
      update_self,update_of_ne]
    exact ⟨⟨_,Scope.dbl (σ 0).property (σ 1).property⟩,fun x =>
      (mem_dbl _ _ _).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)⟩
  | union =>
    simp (disch:=decide) only [unionAx,Formula.Real,real_all,real_iffF,bounded,bel,
      update_self,update_of_ne]
    refine ⟨⟨_,Scope.union (σ 0).property⟩,fun z => (mem_union _ _).trans ?_⟩
    exact ⟨fun ⟨_,p,k⟩ => ⟨⟨_,Scope.down (σ 0).property p⟩,p,k⟩,
      fun ⟨y,p,k⟩ => ⟨y.val,p,k⟩⟩
  | infinity =>
    rw [infinityAx,Formula.Real]
    refine ⟨omegaMember h.numbers,?_⟩
    rw [Head.inductive_real _ (by decide) (by decide),update_self]
    exact (omega_correct _).1
  | reg =>
    simp (disch:=decide) only [regAx,Formula.Real,real_imp,real_all,update_self,update_of_ne]
    rintro ⟨x,m⟩
    obtain ⟨y,p,l⟩ := regular (σ 0).val ⟨x.val,m⟩
    exact ⟨⟨_,Scope.down (σ 0).property p⟩,p,fun z => l z.val⟩
  | sep k n =>
    exact (real_select n).mpr ((FormulaAt.basic k false 0).separate h.schemas
      (Nat.zero_le r) σ ζ 0 (σ 1))

#print axioms omega_correct
#print axioms Working.basic
end GapStudy.ThreeSort.Local.Obj
