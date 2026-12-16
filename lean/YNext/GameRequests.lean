import YNext.GameDescend

/-! Exactly two requests for reflection: a complete failing history,
and a witness on a fixed numerical sheet with a specified sparse
sublist of marks. Whole marked boards and histories are old sets. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B} {a b c : Ord B}

open Hull (Low Rich Core)


def Restore (R : Table B (m+1)) (a b z : B.O) :=
  Claim R (tag B m (snd a)) z ∧ sheet z=sheet a ∧
    ∀ j y, Graph.Entry B.rel (snd b) (B.number j) y →
      packet (stamp m z (φ B.A (sheet b) j))=y

def Game.failing (a : Game T R) : Hull.Query B where
  holds s _ h := Fault T R s h
  defined := by
    intro Y Γ x y z h _ k
    exact exposed (view_Fault T (a.expose Γ) (object (available h)) (object (available k)))

def Game.witness (a : Game T R) : Hull.Query B where
  holds := Restore R
  defined := by
    intro Y Γ x y z h b k
    refine exposed ?_
    have hi : Object B (params Γ) x := object (available h)
    have hb : Object B (params Γ) y := object (available b)
    have hk : Object B (params Γ) z := object (available k)
    have u := a.expose Γ
    unfold Restore
    game_form

structure Locked (T : Case.Table B) (R : Table B (m+1)) (δ : Hull.Gate B) : Prop where
  rich : Rich δ
  fails : ∀ s, Low δ s → Fails T R s → ∃ h, Low δ h ∧ Fault T R s h
  restore : ∀ a b, Low δ a → Low δ b → (∃ z, Restore R a b z) →
    ∃ z, Low δ z ∧ Restore R a b z

theorem Game.lock (a : Game T R) (s : B.O) : ∃ δ, Low δ s ∧ Locked T R δ := by
  let Q : Bool→Hull.Query B := fun b => if b then a.failing else a.witness
  obtain ⟨δ,l,t,h⟩ := Hull.rich_above Q s
  exact ⟨δ,l,t,fun s v q => h true s s v v q,h false⟩

#print axioms Game.lock
end
end YNext.Inside.Language
