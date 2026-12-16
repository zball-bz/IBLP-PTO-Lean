import ZThree.Schemas

/-! Existence of a working scope with the original arithmetic,
the required finite-level schemas and an internal first uncountable
ordinal. The minimization is performed again inside the scope.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {r : ℕ} {a b x : Obj D}

theorem scope_numbers (W : Scope D) (x : W.has (omegaObj D)) : Numerical W :=
  ⟨x,Scope.lower_level x⟩

theorem plain_onto {X : Type} {τ : Input D X} {a b g : X → Obj D}
    (s : Mark W τ a) (t : Mark W τ b) (u : Mark W τ g) :
    Plain W τ (fun z => Onto (a z) (b z) (g z)) :=
  fun {_} h {_ _ _} k =>
    (k.pull (s.widen h)).onto (k.pull (t.widen h)) (k.pull (u.widen h))

theorem covers_grade {X : Type} {τ : Input D X} {a b : X → Obj D}
    (s : Mark W τ a) (t : Mark W τ b) :
    Grade W false 1 τ (fun z => Covers W (a z) (b z)) :=
  Grade.sig.mpr ⟨_,(plain_onto s.fst t.fst (Mark.snd _ _)).grade _ _,fun _ _ => Iff.rfl⟩

def Cardinal (W : Scope D) (a b : Obj D) :=
  W.has b ∧ Ordinal b ∧ ¬Covers W a b ∧ ∀ x, mem x b → Covers W a x

theorem minimize (p : Schemas W (r+1)) (l : W.has a) (t : W.has b)
    (o : Ordinal b) (f : ¬ Covers W a b) : ∃ c, Cardinal W a c := by
  have d := (covers_grade (Mark.const l) (Mark.id W)).neg
  obtain ⟨z,j,w⟩ := (p.rules 1 (by omega)).sep d (Scope.adj t t)
  have g := (w _).mpr ⟨self_adj b,f⟩
  obtain ⟨u,v,k⟩ := regular z ⟨_,g⟩
  obtain ⟨m,n⟩ := (w _).mp v
  have u' : Ordinal u := member_ord (ord_adj o) m
  exact ⟨u,Scope.down j v,u',n,fun _ h => not_not.mp fun q =>
    k _ h ((w _).mpr ⟨(ord_adj o).1 _ m _ h,q⟩)⟩

theorem Cardinal.unique {c : Obj D} (p : Cardinal W a b) (q : Cardinal W a c) : b=c := by
  rcases comparable p.2.1 q.2.1 with l|l|l
  · exact (p.2.2.1 (q.2.2.2 _ l)).elim
  · exact l
  exact (q.2.2.1 (p.2.2.2 _ l)).elim

structure Working (W : Scope D) (r : ℕ) (κ : Obj D) : Prop where
  schemas : Schemas W r
  numbers : Numerical W
  first : Cardinal W (omegaObj D) κ

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local
open Obj
variable {M : Model} {r : ℕ}

theorem working (B : Ground M) (t : LevelCA M (r+1)) :
    ∃ D : Basis M, ∃ _ : OrderedBasis D, D.B.toGround=B ∧
      ∃ W κ, Obj.Working W (r+1) (D:=D) κ := by
  obtain ⟨D,l,e,u,h⟩ := Obj.FirstOmega B (t.weaken (by omega))
  obtain ⟨W,p,k⟩ := with_schemas t (dbl (omegaObj D) u)
  have a := Scope.down p ((mem_dbl _ _ _).mpr (.inl rfl))
  have b := Scope.down p ((mem_dbl _ _ _).mpr (.inr rfl))
  have n : ¬Covers W (omegaObj D) u := fun ⟨g,_,d⟩ => h.2.1 ⟨g,trivial,d⟩
  obtain ⟨κ,w⟩ := minimize k a b h.1 n
  exact ⟨D,l,e,W,κ,k,scope_numbers W a,w⟩

theorem same_arithmetic (A : OmegaY.PTO.Gap.SetTree.Arithmetic M.pred (Arithmetic.Reals M))
    (t : LevelCA M (r+1)) :
    ∃ D : Basis M, ∃ _ : OrderedBasis D, D.B.ar=A ∧
      ∃ W κ, Obj.Working W (r+1) (D:=D) κ := by
  obtain ⟨D,l,e,p⟩ := working ⟨A,t.low⟩ t
  exact ⟨D,l,congrArg Ground.ar e,p⟩

#print axioms working
#print axioms same_arithmetic
end GapStudy.ThreeSort.Local
