import GapNext.FiniteImage

/-! All assignment operations follow from products and bounded separation on the open union. Graphs are represented by actual Kuratowski pairs. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables
open GapStudy.Window GapStudy.RealGap

theorem crossing (P : Products V) (a b : U) : ∃ d, Cross V a b d := by
  obtain ⟨d,q⟩ := P a b
  exact ⟨d,fun z => (q z).trans
    ⟨fun ⟨x,y,h,v,p⟩ => ⟨x,h,y,v,p⟩,fun ⟨x,h,y,v,p⟩ => ⟨x,y,h,v,p⟩⟩⟩

theorem pushed (H : HeadData V) (P : Products V) (a b : U) (R : U → U → U → Prop)
    (d : ∀ {X : Type} {Γ : Set (X → U)} {t u v : X → U}, Term Γ t → Term Γ u → Term Γ v →
      Def V Γ (fun z => R (t z) (u z) (v z))) :
    ∃ g, ∀ x, Mem V x a → ∀ y, Mem V y b → ∀ z, Graph.Pair V z x y → ∀ w, Mem V w b →
      (Graph.Entry V g z w ↔ R x y w) := by
  let T (z w : U) := ∃ x, Mem V x a ∧ ∃ y, Mem V y b ∧ Graph.Pair V z x y ∧ R x y w
  have td : HeadClock.Small₂ V T := by
    intro X Γ t u ht hu
    exact exists_mem (Term.const a) (exists_mem (Term.const b)
      ((pair ((ht.fst id).fst id) ((Term.snd _ id).fst id) (Term.snd _ id)).and
      (d ((Term.snd _ id).fst id) (Term.snd _ id) ((hu.fst id).fst id))))
  obtain ⟨c,h⟩ := crossing P a b
  obtain ⟨g,r⟩ := Window.graph H P c b td
  refine ⟨g,?_⟩
  intro x u y v z p w e
  rw [r]
  constructor
  · rintro ⟨_,_,i,_,j,_,q,t⟩
    obtain ⟨rfl,rfl⟩ := p.injective q
    exact t
  exact fun t => ⟨(h z).mpr ⟨x,u,y,v,p⟩,e,x,u,y,v,p,t⟩

theorem filter (H : HeadData V) (a b f g : U) (R : U → U → Prop) (d : HeadClock.Small₂ V R) :
    Filter V a (Test V R b f g) :=
  Window.cut_set H (exists_mem (Term.const b) (exists_mem (Term.const b)
    ((Def.entry (.const f) ((ident.fst id).fst id) ((Term.snd _ id).fst id)).and
      ((Def.entry (.const g) ((ident.fst id).fst id) (Term.snd _ id)).and
      (d ((Term.snd _ id).fst id) (Term.snd _ id)))))) a

theorem algebra (M : Ground V) (L : Layers M.toHeadData) : Algebra V := by
  let H := M.toHeadData
  letI : Nonempty U := ⟨M.omega⟩
  have P := Window.segment_products (k:=0) (RealGap.segment_layers.mpr ⟨M,L⟩)
  refine ⟨fun x y => ⟨_,(HeadBackground.base H).pair_spec x y⟩,crossing P,?_,?_,?_,?_,
    fun a b f g => filter H a b f g Eq (fun x y => Def.eq x y),
    fun a b f g => filter H a b f g (Mem V) (fun x y => Def.mem x y),?_,?_,?_,envelope M L⟩
  · intro a b
    obtain ⟨f,r⟩ := Window.graph H P a b (R:=fun x y => y=x) (fun x y => Def.eq y x)
    exact ⟨f,fun _ p _ q => (r _ _).trans ((and_iff_right p).trans (and_iff_right q))⟩
  · intro a b c
    obtain ⟨f,r⟩ := Window.graph H P a b (R:=fun _ y => y=c) (fun _ y => Def.eq y (.const _))
    exact ⟨f,fun _ p _ q => (r _ _).trans ((and_iff_right p).trans (and_iff_right q))⟩
  · intro a b f
    exact pushed H P a b (fun x _ t => Graph.Entry V f x t)
      (fun x _ t => Def.entry (.const f) x t)
  · intro a b
    exact pushed H P a b (fun _ y t => t=y) (fun _ y t => Def.eq t y)
  · intro a b f
    exact Window.cut_set H (exists_mem (Term.const b)
      (Def.entry (.const f) (ident.fst id) (Term.snd _ id))) a
  · exact fun a b => Window.cut_set H (Def.neg (Def.mem ident (.const b))) a
  exact fun a b => Window.cut_set H (Def.mem ident (.const b)) a

#print axioms algebra
end Tables
end GapStudy.GapNext.Ceiling
