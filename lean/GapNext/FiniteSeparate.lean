import GapNext.FiniteParam

/-! For a bounded matrix it is enough to evaluate in a transitive envelope of its finitely many parameters. Choosing that envelope needs only the two-object covering axiom. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables
variable {φ : Formula}
def partAt (V : ℕ → U → U → Prop) (b : U) (i : ℕ)
    (x y : {z : U // Mem V z b}) := V i x.val y.val

def inclusion (V : ℕ → U → U → Prop) (b : U) : Fragment V b (partAt V b) :=
  ⟨⟨Subtype.val,Subtype.val_injective⟩,fun _ _ => Iff.rfl,
    fun x => x.property,fun z h => ⟨⟨z,h⟩,rfl⟩⟩

namespace Algebra
variable (A : Algebra V)
include A

theorem envelope (σ : ℕ → U) (l : ℕ) :
    ∃ b, Head.Trans V b ∧ Mem V (σ 0) b ∧ ∀ i<l, Mem V (σ i) b := by
  induction l with
  | zero =>
    obtain ⟨b,h,p,_⟩ := A.cover (σ 0) (σ 0)
    exact ⟨b,h,p,by intros;omega⟩
  | succ l ih =>
    obtain ⟨a,h,s,k⟩ := ih
    obtain ⟨b,t,v,m⟩ := A.cover a (σ l)
    refine ⟨b,t,t _ v _ s,?_⟩
    intro i u
    rcases (Nat.le_of_lt_succ u).lt_or_eq with u|rfl
    · exact t _ v _ (k _ u)
    exact m

theorem separate (m : Matrix true φ) (σ : ℕ → U) (ζ : ℕ → U → Prop) :
    Filter V (σ 1) (fun x => φ.Real V (fun _ => True) (update σ 0 x) ζ) := by
  obtain ⟨b,h,o,p⟩ := A.envelope σ (Reduct.width φ+2)
  let W := {z : U // Mem V z b}
  let F := inclusion V b
  letI : Nonempty W := ⟨⟨σ 0,o⟩⟩
  let ρ (i : ℕ) : W :=
    if u : i<Reduct.width φ+2 then ⟨σ i,p _ u⟩ else ⟨σ 0,o⟩
  let η : ℕ → W → Prop := fun _ _ => False
  have g := h _ (p 1 (by omega))
  apply (F.unary A g ρ η (HeadBackground.weaken m)).iff
  intro x l
  let τ := update ρ 0 (F.back x)
  let τ' := F.emb ∘ τ
  have e : φ.Real (partAt V b) (fun _ => True) τ η ↔
      φ.Real V (fun _ => True) τ' ζ := by
    apply m.absolute F.emb F.faithful _ (fun _ => rfl)
    intro w y t
    exact ⟨⟨y,h _ w.property _ t⟩,rfl⟩
  refine e.trans ((Ren.identity φ).transfer ?_ (fun _ _ => rfl))
  intro i k
  by_cases d : i=0
  · subst i
    simp only [τ',τ,Function.comp_apply,update_self,id_eq,F.right (g _ l)]
  have r : i<Reduct.width φ+2 := by have := BoundedDef.free_lt k;omega
  simp only [τ',τ,Function.comp_apply,id_eq,update_of_ne d,ρ,dif_pos r]
  rfl

#print axioms separate
end Algebra
end Tables
end GapStudy.GapNext.Ceiling
