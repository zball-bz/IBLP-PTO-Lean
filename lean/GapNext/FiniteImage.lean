import GapNext.FiniteHead

/-! Old domains have old images under all total functional graphs already present in the open union. The bound comes from closure under one graph query. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables
open GapStudy.RealGap

theorem range (M : Ground V) (L : Layers M.toHeadData)
    (ma : Mem V a M.carrier) (t : Total V a M.carrier f) :
    ∃ d, Mem V d M.carrier ∧ ∀ y, Mem V y d ↔
      Mem V y M.carrier ∧ ∃ x, Mem V x a ∧ Graph.Entry V f x y := by
  have h : HeadClock.Small₂ V (Graph.Entry V f) := fun x y => Def.entry (.const f) x y
  obtain ⟨δ,B,_,_,_,_,m,w,l,_,p⟩ := Skolem.closure (F:=fun _ : Unit => Graph.Entry V f)
    M (fun _ => h) (omega_below M.toHeadData) ma
  obtain ⟨d,r⟩ := GapStudy.Window.cut_set M.toHeadData
    (exists_mem (Term.const a) (Def.entry (.const f) (Term.snd _ id) (ident.fst id))) B
  refine ⟨d,no_new_subsets M L _ m _ (fun _ q => ((r _).mp q).1),fun y => (r y).trans ?_⟩
  constructor
  · exact fun q => ⟨M.trans _ m _ q.1,q.2⟩
  rintro ⟨e,x,v,k⟩
  obtain ⟨u,g,s⟩ := p () x (l _ w _ v) ⟨_,e,k⟩
  obtain ⟨i,_,j⟩ := t x v
  obtain rfl : u=y := ((j _ (M.trans _ m _ g)).mp s).trans ((j _ e).mp k).symm
  exact ⟨g,x,v,k⟩

theorem collect (M : Ground V) (L : Layers M.toHeadData) : Collect V := by
  constructor
  · intro b e
    obtain rfl := (M.nameA _).mp e
    exact no_new_subsets M L
  intro b e a t f u
  obtain rfl := (M.nameA _).mp e
  exact range M L t u

theorem envelope (M : Ground V) (L : Layers M.toHeadData) (x y : U) :
    ∃ b, Head.Trans V b ∧ Mem V x b ∧ Mem V y b := by
  obtain ⟨a,h⟩ := (HeadBackground.base M.toHeadData).double x y
  obtain ⟨i,g,d,r,l⟩ := L.1 a
  rw [Truth.local_exact] at r
  obtain ⟨_,q⟩ := family M.toHeadData r
  obtain ⟨_,_,k⟩ := r.2.2.2.2
  have t : Head.Trans V d := by
    rw [q.unique k]
    exact q.trans M.toHeadData _ (.inr rfl)
  exact ⟨d,t,t _ l _ ((h _).mpr (.inl rfl)),t _ l _ ((h _).mpr (.inr rfl))⟩

#print axioms collect
end Tables
end GapStudy.GapNext.Ceiling
