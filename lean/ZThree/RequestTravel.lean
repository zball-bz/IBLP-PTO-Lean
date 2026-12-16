import ZThree.RequestTable

/-! The entire sparse request and its domain are small enough to
be transported by the same graph that reflects the requested
gamma cell. -/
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

open Terms
variable {z₀ α β : Obj D} {ψ : Query}

namespace Queries
variable (q : Queries (W:=W) t d g h)
include q

theorem key {x : Obj D} (k : mem x (domain h)) :
    IsKey t (tip A (sheet d)) x := by
  obtain ⟨y,m⟩ := (mem_domain _ _).mp k
  exact ((q.graph.2 _ _).mp m).1.1

theorem lookup {x y : Obj D} : At h x y ↔ UsedKey t d x ∧ At g y (parameter d x) :=
  q.graph.2 _ _

theorem sends_value {x y : Obj D} (p : Segment α g) (m : At (Branch.chain h g) x y) :
    UsedKey t d x ∧ parameter d x=y := by
  obtain ⟨z,r,e⟩ := at_chain.mp m
  have k := q.lookup.mp r
  exact ⟨k.1,p.unique k.2 e⟩

theorem in_image {x y : Obj D} (k : UsedKey t d x) (m : At g y (parameter d x)) :
    At (Branch.chain h g) x (parameter d x) :=
  at_chain.mpr ⟨y,q.lookup.mpr ⟨k,m⟩,m⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem dom_low (H : Gauge W K P G) (m : W.has z₀) (p : Admits z₀) :
    before (domain h) z₀ := by
  obtain ⟨S,rfl⟩ := all_ordinals p.1.1
  exact (before_ordinal _ _).mpr (keys_inside H t (tip A (sheet d)) (fun _ => q.key)
    (Scope.domain q.present) m ((limit_iff _).mp p.1) (ordinal_lt.mp p.2))

theorem below (H : Gauge W K P G) (m : W.has α) (p : Admits α)
    (r : Segment α g) : before h α := by
  obtain ⟨S,rfl⟩ := all_ordinals p.1.1
  have l := (limit_iff _).mp p.1
  have o := ordinal_lt.mp p.2
  have dom := Scope.domain q.present
  have e := keys_finite H t (tip A (sheet d)) (fun _ => q.key)
  refine (before_ordinal _ _).mpr (finite_in_stage H.numbers m l o q.present ?_
    (finite_restrict H.numbers dom q.value q.present e))
  intro z k
  obtain ⟨x,y,rfl⟩ := q.graph.1 _ k
  have u := q.lookup.mp k
  exact (mem_level _ _).mpr (in_pair l (u.1.1.small.up o.1)
    ((before_ordinal _ _).mp (r.dom u.2)))

theorem sent (H : Gauge W K P G) (m : W.has β) (l : W.has z₀) (p : Admits z₀)
    (r : Guide v G θ ψ z₀ α β g i) : before h α ∧ At g h (Branch.chain h g) := by
  have x := q.below H (Scope.lower m r.gap) r.left.allowed r.toSegment
  exact ⟨x,r.sparse _ x _ (q.dom_low H l p) q.value⟩

end Queries
#print axioms Queries.sent
end GapStudy.ThreeSort.Local.Obj.Lab
