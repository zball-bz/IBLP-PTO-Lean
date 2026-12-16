import GapNext.IterateBase

/-! Guarded recursion on the coordinates (band, ordinal) gives every signature a full standard interpretation. Auxiliary variables outside the tuple are immaterial. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling

namespace Ordinary
open Aux Aux.Joint
variable {r : ℕ}
open Ordinal
open scoped Ordinal
noncomputable section

def Prior (z t : Key r) := Earlier t.1 t.2 z

theorem founded (r : ℕ) : WellFounded (Prior (r:=r)) := by
  apply (wellFounded_lt (α:=Fin r)).prod_lex (wellFounded_lt (α:=Ord)) |>.mono
  rintro ⟨i,a⟩ ⟨j,b⟩ (h|⟨h,l⟩)
  · exact .left _ _ h
  change i=j at h
  subst i
  exact .right _ l

open Classical in
def prior (t : Key r) (g : ∀ z, Prior z t → Cart → Prop) : Table r :=
  fun z => if h : Prior z t then g z h else fun _ => False

variable (S : Signature 0 r 3)

def entry (t : Key r) (g : ∀ z, Prior z t → Cart → Prop) (x : Cart) : Prop :=
  ((model (prior t g)).mask t.1 (fun _ => t.2)).holds (x.put (K:=0) (fun _ => t.2)) (S.body t.1)

def result : Table r :=
  (founded r).fix (C:=fun _ => Cart → Prop) (entry S)

theorem solve (i : Fin r) (t : Keys 0 Ord) (x : Cart) :
    (model (result S)).rel i t x ↔
      ((model (result S)).mask i t).holds (x.put t) (S.body i) := by
  have eq : t=(fun _ => t 0) := funext fun j => congrArg t (by omega)
  change result S (i,t 0) x ↔ _
  rw [show result S (i,t 0)=entry S (i,t 0) (fun z _ => result S z)
    from WellFounded.fix_eq _ _ _]
  unfold entry
  conv_rhs => rw [eq]
  apply old _ _ _ _ _ (S.earlier i)
  intro z h
  exact dif_pos (show Prior z (i,t 0) from h)

theorem covered (i : Fin r) (v : Val ℕ Real Ord) :
    Match (v.arg (params 0 3) |>.put (v.ord ∘ keys 0)) v (fun s x => (S.body i).free s x) := by
  constructor
  · intro x e
    have z : x<3 := S.closed _ _ _ e
    simp [Args.put,Val.arg,params,z]
  · intro x e
    have z : x<3 := S.closed _ _ _ e
    simp [Args.put,Val.arg,params,z]
  intro x e
  have z : x<0+1+3 := S.closed _ _ _ e
  by_cases h : x<0+1
  · obtain rfl : x=0 := by omega
    rfl
  have w : x-(0+1)<3 := by omega
  simp [Args.put,show x≠0 by omega,w,Val.arg,params,Nat.add_sub_of_le (not_lt.mp h)]

theorem recursion (i : Fin r) : (model (result S)).valid (F.recursion i (S.body i)) := by
  intro v
  rw [F.recursion,F.holds_iff,F.holds_both,Aux.Frame.holds,Aux.Frame.atom,
    Aux.Frame.holds,Aux.Frame.atom,Aux.Frame.guard _ _ _ _ (S.clean i),solve]
  have q : (model (result S)).legal (v.ord ∘ keys 0) :=
    fun j k _ => .inr (congrArg _ (show j=k by omega))
  exact (Match.holds _ _ (covered S i v)).trans (and_iff_right q).symm

#print axioms recursion
end
end Ordinary
end GapStudy.GapNext.Iterate
