import GapNext.WCoordinates

/-! If each smaller address has a chart in a single closed level, scanning that level
builds the next chart. The current chart and its ordinal sum are not hypotheses. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
open BoundedDef Bare Bare.Reglue
open Windowed.Words (slot slot_lt slot_inj slot_member)
variable {b : Limit H}
    {S : Names.System (Index H 0) (Symbol H 0)} {P : ℕ → S.Obj → S.Obj → Prop}
    {C : Coding H P}
namespace Model
variable (M : Model H b S P) (q : HeadClock.Model.Query S C)
    (D : Copy C M.head) {i j : Slot H 0 b} {x y z : S.Obj}

open Bare.Reglue (draw)
def ChartIn (i : Slot H 0 b) (p : S.Obj) :=
  Bare.Reglue.Present P p M.head.height (M.tag D i) (M.position i) (M.idx i)

include q
theorem chart_pos {p : S.Obj} (u : M.ChartIn D i p) :
    Pos M.head (M.tag D i) (M.position i) (M.idx i) := by
  obtain ⟨g,_,e⟩ := u
  exact ⟨M.tag_old D i,M.position_old q D i,asPrefix.mpr ⟨g,e⟩⟩

theorem extend_chart {p w : S.Obj} (s : Step P p w) (r : RoomFor M.head p)
    (l : Mem P (M.idx i) p) (cl : Closed P p)
    (prev : ∀ j, j < i → M.ChartIn D j p) :
    M.ChartIn D i w := by
  obtain ⟨g,t,d⟩ := draw M.head s r.omega r.2.2 l cl
  have body {x y z} (m : Thin.Index.Row P g x y z) : Pos M.head x y z ∧ Mem P z (M.idx i) := by
    obtain ⟨w,m,k⟩ := m
    obtain ⟨x',y',z',a,b,c,e,f,_,n⟩ := (d _).mp m
    obtain ⟨rfl,rfl,rfl⟩ := k.injective e
    exact ⟨⟨a,b,asPrefix.mpr ⟨f,n⟩⟩,c⟩
  have place {j} (v : j < i) : Thin.Index.Row P g (M.tag D j) (M.position j) (M.idx j) := by
    have a := M.tag_old D j
    have h := M.position_old q D j
    have m := M.idx_mem.mpr v
    obtain ⟨p₀,p₁,p₂⟩ := cl.pair _ _ (r.1 _ r.2.2 _ a) (r.1 _ r.2.2 _ h)
    obtain ⟨u,_,k⟩ := cl.pair _ _ p₁ (r.1 _ l _ m)
    exact ⟨u,(d _).mpr ⟨_,_,_,a,h,m,⟨_,p₂,k⟩,prev _ v⟩,p₀,p₂,k⟩
  refine ⟨g,t,M.ordinal i,?_,?_,?_,?_⟩
  · intro u m
    obtain ⟨x,y,z,_,_,e,k,_⟩ := (d u).mp m
    have v := (body (x:=x) (y:=y) (z:=z) ⟨u,m,k⟩).1
    obtain ⟨j,f,rfl⟩ := (M.below i z).mp e
    have a := ((M.chart_pos q D (prev j f)).cmp v).1.mp rfl
    exact ⟨x,y,_,(M.point_iff q D).mpr ⟨_,f,a⟩,e,k⟩
  · intro x y v
    obtain ⟨j,l,rfl,rfl⟩ := (M.point_iff q D).mp v
    exact ⟨_,place l⟩
  · intro z m
    obtain ⟨j,k,rfl⟩ := (M.below _ _).mp m
    exact ⟨_,_,place k⟩
  exact fun _ _ _ m _ _ _ k => (body m).1.cmp (body k).1

theorem chart_old (a : i.lead = zNum H) : M.ChartIn D i M.head.carrier := by
  have l : i=M.base i.tail := Subtype.ext (Slot.old a)
  have z : Thin.Index.Zero P (M.tag D i) := by
    unfold tag
    rw [a]
    intro x m
    obtain ⟨j,_,t⟩ := slot_member D (n:=zNum H) m
    exact below_zero _ t
  unfold ChartIn
  rw [show M.idx i = M.position i from congrArg M.idx l]
  exact zero_present M.head z (M.position_old q D i)
#print axioms extend_chart
end Model
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

