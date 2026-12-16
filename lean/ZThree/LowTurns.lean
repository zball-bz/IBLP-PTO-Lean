import ZThree.ShiftStage

/-! At slot zero there is no endpoint cut. At slot one an
endpoint cut has a slot-zero supplier, whose complete record
is bounded by the old data. All interior calls are unchanged.
-/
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

open Terms
variable [_root_.Countable M.R] [_root_.Countable M.F]
    {v : Generic W K P} {θ : Query} {c r l : Obj D} {k : M.N} {n : ℕ}

def Portable (v : Generic W K P) (G : Obj D) (θ : Query) (n : ℕ) :=
  ∀ a b, FixedLevel v a → FixedLevel v b → ∀ d, before d a → before d b →
    v.marking (G:=G) θ a (tag D n) d → v.marking (G:=G) θ b (tag D n) d

theorem carry_request (e : Plays t H v θ) (l' : n≤1)
    (ih : ∀ j, j<n → Portable v G θ j)
    (a : FixedLevel v c) (b : FixedLevel v l) (q : Visible t v c (tag D n) d)
    (_m : before d c) (y : before d l) (p : Requested t v G θ c d k u) :
    Requested t v G θ l d k u := by
  refine ⟨p.1,?_⟩
  have f := p.2
  by_cases r : cutAt t d k=top D
  · rw [r,replaced] at f ⊢
    have w : mem (cutSlot t d k) (tag D n) := (q.room _ p.1.gate.cut).2 r
    obtain ⟨j,tj,g⟩ := (tag_prev _ _).mp w
    obtain rfl : j=0 := by omega
    rw [←g] at f ⊢
    have k' : Win v G θ c (top D) u := ⟨a.owned,f⟩
    obtain ⟨S,rfl,_,_⟩ := b.opened
    have z := p.1.inside H q.board r a.space k'.before (k'.visible e)
      b.owned b.fixed ((before_ordinal _ _).mp y)
    exact ih 0 tj c _ a b u k'.before ((before_ordinal _ _).mpr z) f
  rw [retained r] at f ⊢
  exact f

theorem carry_win (e : Plays t H v θ) (l' : n≤1)
    (ih : ∀ j, j<n → Portable v G θ j) : Portable v G θ n := by
  intro a b A' B' d d₁ d₂ q
  let Q := fun s => before s a ∧ v.marking (G:=G) θ a (tag D n) s
  have c := tag_mem D n
  have num := Scope.down H.numbers.omega c
  have k : v.Supported (OneArg D) Q :=
    (v.plain (Plain.before (Mark.id W) (Mark.const A'.owned))).and
      (v.gamma H θ (Mark.const A'.owned) (Mark.const num) (Mark.id W))
  have start {s} (p : Q s) : Win v G θ a (tag D n) s := ⟨A'.owned,p.2⟩
  have read {s} (w : before s b) (p : Q s) : Visible t v b (tag D n) s :=
    (legal_shift H B' w c).mpr ((legal_shift H A' p.1 c).mp ((start p).visible e))
  refine (defense_direct e B'.space c d₂ (Q:=Q) ⟨d₁,q⟩ k
    (fun _ => read) (fun _ _ p => (start p).good e) ?_ ?_).marking
  · intro s w p x u m
    have l := read w p
    have h := carry_request e l' ih B' A' l w p.1 m
    obtain ⟨z,y,t⟩ := (start p).next e h
    obtain ⟨j,f⟩ := move_reply H A' B' c p.1 w ((start p).supplier e h)
      (m.below l w) y t
    exact ⟨_,(actual_part B'.owned B'.space.selected.allowed).mpr j,f⟩
  intro s w p x u y m f t
  have l := read w p
  have h := carry_request e l' ih B' A' l w p.1 m
  obtain ⟨j,r⟩ := move_reply H B' A' c w p.1 (m.below l w)
    ((start p).supplier e h) f t
  exact ⟨j,((start p).after e h j r).marking⟩

#print axioms carry_win

theorem both_turns (e : Plays t H v θ) (h : n≤1) : Portable v G θ n := by
  induction n using Nat.strongRecOn with
  | ind n ih => exact carry_win e h (fun j p => ih j p (by omega))

theorem initial_stable (e : Engine.Implements G θ (program t H).row) : InitialStable H θ := by
  intro v n h a b u w x y d p q
  have m := both_turns (plays_of (t:=t) e v) h
  exact ⟨m a b ⟨u,.inr x⟩ ⟨w,.inr y⟩ d p q,m b a ⟨w,.inr y⟩ ⟨u,.inr x⟩ d q p⟩

theorem actual_reflection (t : History.TrueArithmetic M) (H : Gauge W K P G)
    {r : ℕ} (w : Prepared W (r+1) K) :
    ∃ φ ψ f, Engine.Implements G φ (program t H).row ∧
      Engine.Tests G ψ (program t H).request ∧ Stations H φ ψ (r+1) f ∧
        ∃ v : Generic W K P, v.Enough G φ [ψ] :=
  activate (program t H) (fun _ e => initial_stable e) w

#print axioms initial_stable
#print axioms actual_reflection
end GapStudy.ThreeSort.Local.Obj.Lab
