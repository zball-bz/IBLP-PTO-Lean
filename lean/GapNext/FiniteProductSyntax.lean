import GapNext.FiniteAlgebra

/-! Fixed formulas for pairing, products and the two maps extending an assignment by one coordinate. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables.Syntax
variable {σ : ℕ → U} {ζ : ℕ → U → Prop} {D : (U → Prop) → Prop}

def couple : Formula := .all 0 (.all 1 (.ex 2 (Graph.pair 2 0 1)))
def cross : Formula :=
  .all 0 (.all 1 (.ex 2 (.all 3 (iffF (bel 3 2)
    (Thin.bounded 4 0 (Thin.bounded 5 1 (Graph.pair 3 4 5)))))))

def mapAx (i : ℕ) : Formula :=
  .all 0 (.all 1 (.all 2 (.ex 3 (.all 4 (.imp (bel 4 0)
    (.all 5 (.imp (bel 5 1) (iffF (Graph.entry 3 4 5) (.eq 5 i)))))))))

def liftAx (r : Formula) : Formula :=
  .all 0 (.all 1 (.all 2 (.ex 3 (.all 4 (.imp (bel 4 0)
    (.all 5 (.imp (bel 5 1) (.all 6 (.imp (Graph.pair 6 4 5)
      (.all 7 (.imp (bel 7 1) (iffF (Graph.entry 3 6 7) r))))))))))))

def identity := mapAx 4
def const := mapAx 2
def push := liftAx (Graph.entry 2 4 7)
def last := liftAx (.eq 7 5)

def beginAx := couple.and (cross.and (identity.and (const.and (push.and last))))

theorem first : beginAx.firstOrder := by
  simp [beginAx,couple,cross,identity,const,mapAx,push,last,liftAx,firstOrder,Formula.all,
    Formula.imp,iffF,bel,Thin.bounded,Graph.pair_first,Graph.entry_first]

theorem couple_real : couple.Real V D σ ζ ↔ ∀ x y, ∃ z, Graph.Pair V z x y := by
  simp (disch := decide) only [couple,real_all,Real,Graph.pair_real,update_self,update_of_ne]

theorem cross_real : cross.Real V D σ ζ ↔ ∀ a b, ∃ d, Cross V a b d := by
  simp (disch := decide) only [cross,Cross,real_all,Real,real_iffF,Thin.bounded,bel,Mem,
    Graph.pair_real,update_self,update_of_ne]

theorem identity_real : identity.Real V D σ ζ ↔
    ∀ a b, ∃ f, ∀ x, Mem V x a → ∀ y, Mem V y b → (Graph.Entry V f x y ↔ y=x) := by
  simp (disch := decide) only [identity,mapAx,real_all,real_imp,Real,real_iffF,bel,Mem,
    Graph.entry_real,update_self,update_of_ne]
  exact forall_congr' fun a => forall_congr' fun _ => ⟨fun h => h a,fun h _ => h⟩

theorem const_real : const.Real V D σ ζ ↔
    ∀ a b c, ∃ f, ∀ x, Mem V x a → ∀ y, Mem V y b → (Graph.Entry V f x y ↔ y=c) := by
  simp (disch := decide) only [const,mapAx,real_all,real_imp,Real,real_iffF,bel,Mem,
    Graph.entry_real,update_self,update_of_ne]

theorem push_real : push.Real V D σ ζ ↔ ∀ a b f, ∃ g, Push V a b f g := by
  simp (disch := decide) only [push,Push,liftAx,real_all,real_imp,Real,real_iffF,bel,Mem,
    Graph.pair_real,Graph.entry_real,update_self,update_of_ne]

theorem last_real : last.Real V D σ ζ ↔ ∀ a b, ∃ g, Last V a b g := by
  simp (disch := decide) only [last,Last,liftAx,real_all,real_imp,Real,real_iffF,bel,Mem,
    Graph.pair_real,Graph.entry_real,update_self,update_of_ne]
  exact forall_congr' fun a => forall_congr' fun _ => ⟨fun h => h a,fun h _ => h⟩

#print axioms first
end Tables.Syntax
end GapStudy.GapNext.Ceiling
