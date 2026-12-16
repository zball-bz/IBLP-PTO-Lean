import YNext.GameRoof

/-! The horizontal move is needed only on a terminal red pair in
a positive band. The preceding parameters may be arbitrarily large.
Only the immediate incoming edge supplies a lower bound. -/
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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}


structure LastPair (s : B.O) (i : B.N) : Prop where
  adj : edge B.A (sheet s) i (tip B.A (sheet s))
  blue : slot B.A (sheet s) (tip B.A (sheet s))=1
  idle : ¬hot B.A (sheet s) (tip B.A (sheet s))
  pos : 0< i
  cont : ¬start B.A (sheet s) i

def Margin (s : B.O) (i : B.N) (U : Moment B (m+1)) :=
  ∀ j, edge B.A (sheet s) j i →
    Adj (stamp m s j) U ∧ (hot B.A (sheet s) j →
      (stamp m s (rho B.A (sheet s) j)).digit≤U.digit)

def EarlierPair (m : ℕ) (s d : B.O) (i : B.N) :=
  ∀ j, listed s j → j< i → stamp m d j=stamp m s j

structure Dropped (m : ℕ) (s d : B.O) (i : B.N) : Prop where
  pair : LastPair s i
  lawful : Lawful m d
  same : sheet d=sheet s
  keep : EarlierPair m s d i
  lower : Promote (stamp m d i) (stamp m s i)

theorem view_LastPair (q : Object B Γ u) (a : Number B Γ x) :
    Def B.H Γ (fun z => LastPair (u z) (x z)) := by
  have p : Def B.H Γ (fun z => edge B.A (sheet (u z)) (x z) (tip B.A (sheet (u z))) ∧
      slot B.A (sheet (u z)) (tip B.A (sheet (u z)))=1 ∧
      ¬hot B.A (sheet (u z)) (tip B.A (sheet (u z))) ∧
      0<x z ∧ ¬start B.A (sheet (u z)) (x z)) := by inside_form
  exact p.congr fun _ => ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun f => ⟨f.adj,f.blue,f.idle,f.pos,f.cont⟩⟩

theorem view_EarlierPair (q : Object B Γ u) (p : Object B Γ v) (a : Number B Γ x) (m : ℕ) :
    Def B.H Γ (fun z => EarlierPair m (u z) (v z) (x z)) := by
  unfold EarlierPair
  inside_form

theorem view_Promote (s₁ : Seen B Γ t₁) (s₂ : Seen B Γ t₂) :
    Def B.H Γ (fun z => Promote (t₁ z) (t₂ z)) := by unfold Promote;inside_form

theorem view_Dropped (q : Object B Γ u) (p : Object B Γ v) (a : Number B Γ x) (m : ℕ) :
    Def B.H Γ (fun z => Dropped m (u z) (v z) (x z)) := by
  have t : Def B.H Γ (fun z => LastPair (u z) (x z) ∧ Lawful m (v z) ∧
      sheet (v z)=sheet (u z) ∧ EarlierPair m (u z) (v z) (x z) ∧
      Promote (stamp m (v z) (x z)) (stamp m (u z) (x z))) := by inside_form
  exact t.congr fun _ => ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun f => ⟨f.pair,f.lawful,f.same,f.keep,f.lower⟩⟩

namespace LastPair
variable (t : LastPair s i)
include t

theorem dormant (a : Lawful m s) : ¬hot B.A (sheet s) i :=
  fun e => (pos_one B.A).ne' (t.blue.symm.trans (a.route.next _ _ t.adj e).2)

theorem before (a : Lawful m s) (v : listed s j) (b : hot B.A (sheet s) j) : j< i := by
  have x := lt_of_le_of_ne (a.stem.max _ v) (fun e => t.idle (e ▸ b))
  exact lt_of_le_of_ne (a.stem.tight _ _ _ t.adj v x) (fun e => t.dormant a (e ▸ b))

theorem tail (a : Lawful m s) (v : listed s j) (p : i≤j) :
    j=i ∨ j=tip B.A (sheet s) := by
  rcases p.eq_or_lt with h|h
  · exact .inl h.symm
  exact .inr (le_antisymm (a.stem.max _ v) (a.stem.between t.adj v h))

theorem follows (a : Lawful m s) : Adj (stamp m s i) (stamp m s (tip B.A (sheet s))) :=
  (a.edge _ _ t.adj).2 (fun e => (pos_one B.A).ne' (t.blue.symm.trans (a.stem.begins _ t.adj.right e)))

theorem one (a : Lawful m s) : (stamp m s (tip B.A (sheet s))).slot=1 :=
  (a.tone t.adj.right).one.mpr t.blue

theorem zero (a : Lawful m s) : (stamp m s i).slot=0 :=
  ((t.follows a).beforeOne (t.one a)).1

theorem change {g : B.O} (q : sheet g=sheet s) : LastPair g i := by
  exact ⟨by rw [q];exact t.adj,by rw [q];exact t.blue,by rw [q];exact t.idle,t.pos,
    by rw [q];exact t.cont⟩

end LastPair

namespace Dropped
variable (b : Dropped m s d i)
include b

theorem last : LastPair d i := b.pair.change b.same

theorem margin (a : Lawful m s) : Margin s i (stamp m d i) := by
  intro j e
  have u := b.keep _ e.left e.lt
  have q : edge B.A (sheet d) j i := by rw [b.same];exact e
  refine ⟨u ▸ (b.lawful.edge _ _ q).2 b.last.cont,?_⟩
  intro z
  have f := (a.route.link _ e.left z).dest a.route
  have w := (b.lawful.link _ q.left (by rw [b.same];exact z)).child _ q
  rw [b.same,b.keep _ f.1 (f.2.2.2.2.trans e.lt)] at w
  exact w

end Dropped
#print axioms Dropped.margin
end
end YNext.Inside.Language
