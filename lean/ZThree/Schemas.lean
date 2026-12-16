import ZThree.StepRules

/-!
For every positive standard level we obtain separation and partial
collection for the supported object-level hierarchy, with both
bounded quantifiers, same-polarity quantification, and exact cost.
This is independent of the verification of the reflection argument.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {j : ℕ} {a μ : Obj D} {P : Obj D → Obj D → Prop}

def SigmaCollect (W : Scope D) (r : ℕ) :=
  ∀ ⦃R : Obj D → Obj D → Prop⦄ ⦃a : Obj D⦄,
    Grade W false r (TwoArgs D) (fun w => R w.1 w.2) → W.has a → Collects W a R

theorem union_pair {x y b : Obj D} (m : mem (pair x y) b) :
    mem x (union (union b)) ∧ mem y (union (union b)) := by
  have d := (mem_union (dbl x y) b).mpr ⟨_,m,(mem_dbl _ _ _).mpr (.inr rfl)⟩
  exact ⟨(mem_union _ _).mpr ⟨_,d,(mem_dbl _ _ _).mpr (.inl rfl)⟩,
    (mem_union _ _).mpr ⟨_,d,(mem_dbl _ _ _).mpr (.inr rfl)⟩⟩

theorem Collection.sigma (s : Rules W j) (k : Collection W j) : SigmaCollect W (j+1) := by
  intro R a p h
  obtain ⟨Q,d,e⟩ := Grade.sig.mp p
  let F := fun x w => ∃ y, before y w ∧ ∃ z, before z w ∧ w=pair y z ∧ Q ((x,y),z)
  have f : Grade W true j (TwoArgs D) (fun w => F w.1 w.2) := by
    let g := ((Subst.one (Mark.left (D:=D) W)).bind (Mark.right W))
    have t := d.comp (Subst.up (Subst.two (Mark.id W).fst (Mark.snd W (OneArg D))))
    exact (s.unpack t).comp g
  obtain ⟨b,u,t⟩ := k (R:=F) f h
  refine ⟨union (union b),Scope.union (Scope.union u),?_⟩
  rintro x m ⟨y,n,l⟩
  have a := Scope.down h m
  obtain ⟨z,q,v⟩ := (e _ (.two a n)).mp l
  have w : ∃ w, W.has w ∧ F x w :=
    ⟨_,Scope.pair n q,_,(before_pair _ _).1,_,(before_pair _ _).2,rfl,v⟩
  obtain ⟨_,j,y',_,z',_,rfl,c⟩ := t _ m w
  have g := union_pair j
  have k := Scope.union (Scope.union u)
  exact ⟨_,g.1,(e _ (.two a (Scope.down k g.1))).mpr ⟨_,Scope.down k g.2,c⟩⟩

structure Schemas (W : Scope D) (r : ℕ) : Prop where
  rules : ∀ i, i ≤ r → Rules W i
  collect : ∀ i, i < r → Collection W i
  sigma : ∀ i, i < r → SigmaCollect W (i+1)

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local.Obj
open Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {r : ℕ} {μ : Obj D}

theorem Branch.rules (h : Branch μ W) (t : LevelCA M r) : Rules W r := by
  induction r with
  | zero => exact Rules.base _
  | succ i ih =>
    have p := ih (t.weaken (Nat.le_succ _))
    exact p.step (h.collect t p)

theorem Branch.schemas (h : Branch μ W) (t : LevelCA M r) : Schemas W r :=
  ⟨fun _ p => h.rules (t.weaken p),
   fun _ p => h.collect (t.weaken p) (h.rules (t.weaken (Nat.le_of_lt p))),
   fun _ p => (h.collect (t.weaken p) (h.rules (t.weaken (Nat.le_of_lt p)))).sigma
     (h.rules (t.weaken (Nat.le_of_lt p)))⟩

theorem with_schemas (t : LevelCA M r) (a : Obj D) :
    ∃ W : Scope D, W.has a ∧ Schemas W r := by
  obtain ⟨μ,W,_,h,_,p⟩ := target a
  exact ⟨W,p,h.schemas t⟩

#print axioms Collection.sigma
#print axioms Branch.schemas
#print axioms with_schemas
end GapStudy.ThreeSort.Local.Obj
