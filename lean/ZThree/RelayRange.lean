import ZThree.ProjectionFields

/-! If a restricted terminal map still represents every output
of the protected composite, all inputs used by that composite
retain their values. Strict order makes those inputs unique.
-/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}


def Outputs (g h : Obj D) := ∀ ⦃x y⦄, At g x y → ∃ z, At h z y

theorem Outputs.refl (g : Obj D) : Outputs g g := fun _ _ k => ⟨_,k⟩

theorem Outputs.trans (p : Outputs g h) (q : Outputs h s) : Outputs g s := by
  intro x y k
  obtain ⟨z,t⟩ := p k
  exact q t

theorem Outputs.by_sub (p : Sub g h) : Outputs g h := fun _ _ k => ⟨_,p _ k⟩

theorem chain_outputs (g h : Obj D) : Outputs (Branch.chain g h) h := by
  intro x y k
  obtain ⟨z,_,v⟩ := at_chain.mp k
  exact ⟨z,v⟩

theorem map_inj (p : Segment s g) {x y z : Obj D} (e : At g x z) (f : At g y z) :
    x=y := by
  rcases tri x y with l|l|l
  · exact (irrefl _ (p.strict e f l)).elim
  · exact l
  exact (irrefl _ (p.strict f e l)).elim

theorem Outputs.pull (q : Outputs d h) (p : Segment s g) (u : Sub h g)
    {x y z : Obj D} (k : At d x z) (m : At g y z) : At h y z := by
  obtain ⟨i,l⟩ := q k
  exact map_inj p (u _ l) m ▸ l

theorem Outputs.shrink (a : Outputs d h) (g' : Segment s g) (u : Sub h g)
    (f : Outputs d (trim c g)) : Outputs d (trim c h) := by
  intro x y k
  obtain ⟨z,t⟩ := f k
  exact ⟨z,at_trim.mpr ⟨(at_trim.mp t).1,a.pull g' u k (at_trim.mp t).2⟩⟩

theorem Outputs.exact (p : Outputs g h) (d : Segment u g) (e : Bare h)
    (l : Sub h g) : h=g := by
  refine e.eq d.bare fun _ _ => ⟨l _,?_⟩
  intro m
  exact p.pull d l m m

theorem Outputs.composite (p : Outputs (Branch.chain d g) h) (a : Segment s g)
    (e : Sub h g) : Branch.chain d h=Branch.chain d g := by
  refine (chained _ _).1.eq (chained _ _).1 fun x y => ⟨chain_mono (.refl _) e _,?_⟩
  intro k
  obtain ⟨z,t,m⟩ := at_chain.mp k
  exact at_chain.mpr ⟨z,t,p.pull a e k m⟩

theorem restrict_pass (p : Pass v s i j g) (d : Segment s h) (u : Sub h g)
    (e : ∃ x, At h x j) : Pass v s i j h := by
  obtain ⟨x,y⟩ := e
  refine ⟨d,map_inj p.toSegment (u _ y) p.first ▸ y,?_⟩
  intro a b k t m
  rw [(d.no_change p.toSegment u k).2]
  exact p.protects (u _ k) t m

theorem Board.outputs (p : Board t d) (h : Ray A (sheet d) l m n) :
    Outputs (rayAt d m n) (J d n) := by
  by_cases e : Arith.Moves.e A (sheet d) n=m
  · rw [p.one_ray h e]
    exact .refl _
  rw [p.long_ray h e]
  exact chain_outputs _ _

#print axioms Outputs.shrink
#print axioms Outputs.composite
#print axioms restrict_pass
end GapStudy.ThreeSort.Local.Obj.Lab
