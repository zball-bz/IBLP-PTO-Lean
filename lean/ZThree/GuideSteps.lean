import ZThree.Guides

/-! A single graph and all its restrictions used in successive
members of a growing family. The lower endpoint of the protected
interval may move right, while the fixed initial part does not.
-/
namespace GapStudy.ThreeSort.Local.Obj.Branch
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T A B L : Space D} {P G a b c d g h x y u w z i : Obj D}
    {v : Generic W K P} {φ ψ : Query} {j : Obj D → Obj D}

def ExtendsAt (v : Generic W K P) (G : Obj D) (φ ψ : Query)
    (z a b g : Obj D) :=
  ListedAt a b ∧ ∀ i, Here i → Guide v G φ ψ z a b g i

structure Reach (v : Generic W K P) (G : Obj D) (φ ψ : Query)
    (z u a b g : Obj D) : Prop where
  root : ExtendsAt v G φ ψ z a b g
  steps : ∀ ⦃x y⦄, At g x y → (u=x ∨ before u x) → v.position x →
    ExtendsAt v G φ ψ z x y (trim x g)

theorem ExtendsAt.base (d : ExtendsAt v G φ ψ z a b g) :
    Guide v G φ ψ z a b g (natObj D D.B.zero) := d.2 _ (nat_mem _ _)

theorem ExtendsAt.retained (d : ExtendsAt v G φ ψ z a b g) : Held a b g :=
  ⟨d.base.graph,d.1⟩

theorem Reach.arrow (q : Reach v G φ ψ z u a b g) (m : At g u w) :
    Arrow v a b u w g :=
  ⟨⟨q.root.base.toSegment,m,fun _ _ s l p =>
    ⟨(q.steps s l p).base.right,(q.steps s l p).retained⟩⟩,q.root.retained⟩

theorem Reach.next (q : Reach v G φ ψ z u a b g) (l : before u x) :
    Reach v G φ ψ z x a b g :=
  ⟨q.root,fun _ _ m k => q.steps m
    (.inr (k.elim (fun h => h ▸ l) (trans l)))⟩

theorem Reach.cut (q : Reach v G φ ψ z u a b g) (r : At g x y)
    (l : u=x ∨ before u x) (p : v.position x) :
    Reach v G φ ψ z u x y (trim x g) := by
  refine ⟨q.steps r l p,?_⟩
  intro c d m k h
  obtain ⟨i,t⟩ := at_trim.mp m
  rw [trim_twice i]
  exact q.steps t k h

theorem restrict_graph (h : GraphOf (level B) j g) (t : S ≤ B) :
    GraphOf (level S) j (trim (ordinal S) g) := by
  intro z
  constructor
  · intro k
    obtain ⟨x,y,rfl⟩ := (trimmed _ _).1 _ k
    obtain ⟨p,q⟩ := at_trim.mp k
    exact ⟨_,(level_order _ _).mpr p,congrArg _ (h.read.mp q).2.symm⟩
  rintro ⟨x,q,rfl⟩
  exact at_trim.mpr ⟨(level_order _ _).mp q,h.read.mpr ⟨(mem_level _ _).mpr
    (((mem_level _ _).mp q).up t),rfl⟩⟩

theorem horizontal (l : L ≤ S) (k : S < T) (s : v.position (ordinal S))
    (t : v.position (ordinal T)) (h : v.mirror G φ ψ S T id i) :
    ∃ g, Guide v G φ ψ (ordinal L) (ordinal S) (ordinal T) g i ∧
      GraphOf (level S) id g := by
  obtain ⟨g,p,q⟩ := local_id ((limit_iff _).mp t.allowed.1) (level_lower k)
  exact ⟨g,of_function (strict_id _) (keeps_id _ _) (sparse_id _ _) l (fun _ _ => rfl) p q s t k h,q⟩

#print axioms Reach.arrow
#print axioms Reach.cut
#print axioms horizontal
end GapStudy.ThreeSort.Local.Obj.Branch
