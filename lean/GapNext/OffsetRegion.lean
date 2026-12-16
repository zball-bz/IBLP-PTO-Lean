import GapNext.IterateWindow

/-! Transitive restrictions at internal limit offsets in the final open block. No external well-foundedness of the ambient ordinal sort is assumed. -/
namespace GapStudy.GapNext.Offset
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling Iterate
variable {d₀ : ℕ} {S : Chain V d₀}


structure Region (V : ℕ → U → U → Prop) (d : ℕ) extends Chain V d where
  atOrd : U
  limit : Endpoint.Limit V atOrd
  infinite : Mem V M.omega atOrd
  clock : U
  carrier : U
  chart : toChain.Stage atOrd clock carrier

theorem above (S : Chain V d₀) (q : U) (e : Mem V q S.M.height) :
    ∃ C : Region V d₀, C.toChain=S ∧ Mem V q C.atOrd := by
  obtain ⟨δ,_,h,l,v,m,_⟩ :=
    RealGap.Skolem.closure (F:=fun _ : Empty => fun _ _ => False)
      S.M (fun i => i.elim) e ((S.head.old _).mp S.M.shared)
  obtain ⟨c,d,f⟩ := S.stage l
  exact ⟨⟨S,δ,m,v,c,d,f⟩,rfl,h⟩

theorem capture (S : Chain V d₀) (l : Exhaust S.head S.R) (x : U) :
    ∃ C : Region V d₀, C.toChain=S ∧ Mem V x C.carrier := by
  obtain ⟨q,c,g,d,p,r,m⟩ := l x
  obtain ⟨B,rfl⟩ := makeBook S.head r (head_at S.M r (pos_cut p S.num))
  have f : S.Stage q c B.last := ⟨p,B,rfl⟩
  obtain ⟨C,t,u⟩ := above S q p.right
  subst S
  exact ⟨C,rfl,Chain.Stage.trans C.chart _ (Chain.Stage.compare f C.chart u).2 _ m⟩

namespace Region
variable (C : Region V d₀)

abbrev Obj := {x // Mem V x C.carrier}
def rel (i : ℕ) (x y : C.Obj) := V i x.val y.val

theorem trans : Head.Trans V C.carrier := Chain.Stage.trans C.chart
theorem down (x : C.Obj) (y : U) (e : Mem V y x.val) : Mem V y C.carrier :=
  C.trans _ x.property _ e

theorem old (e : V 9 x x) : Mem V x C.carrier :=
  Chain.Stage.sub C.chart _ ((C.head.old _).mp e)

theorem before (l : Mem V i C.clock) : ∃ q j a, Mem V q C.atOrd ∧
    C.toChain.Stage q j a ∧ Mem V i j := by
  obtain ⟨u,v,g,h⟩ := C.chart.1.previous l
  rcases h with h|⟨rfl,h⟩
  · obtain ⟨j,a,t⟩ := C.toChain.stage (omega_below C.head)
    exact ⟨_,_,_,C.infinite,t,g.lt t.1 (.inl h)⟩
  obtain ⟨q,m,k⟩ := C.limit _ h
  obtain ⟨j,a,t⟩ := C.toChain.stage (C.head.height_ord.1 _ C.chart.1.right _ k)
  exact ⟨_,_,_,k,t,g.lt t.1 (.inr ⟨rfl,m⟩)⟩

#print axioms before
end Region
end GapStudy.GapNext.Offset
