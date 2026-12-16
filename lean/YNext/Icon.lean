import YNext.Change

/-! A price contraction is the exact inverse of an owner change on
all previously exposed marks. This is an equality in the old Icon
predicate, including the flag identifying segment starts. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}
open IBLP IBLP.WF030.Board IBLP.WF030.Block
variable {s t : Board} {k₀ : Block} {g h : Graph}

variable {L K V : ℕ→Tag r}

def Room (u : Tag r) : Prop :=
  u.owner.low.free ∧ ∀ a : Strip r, u.role=some a → a.high<u.owner.low

structure Visible (s : Board) (L : ℕ→Tag r) : Prop extends Written s L where
  room : ∀ i, s.on i → Room (L i)

namespace SameStrip
variable {P Q : Strip r}

theorem recover (m : SameStrip S f P Q) (g : Shift S D C p f) (l : P.high<C.low) : P=Q := by
  have e := m.eq
  rw [g.fix _ (P.span.trans l)] at e
  have a := g.fixed m.body (show P.body.Before C from l)
  cases P;cases Q;congr;exact a.symm
end SameStrip

namespace SameRole
theorem early (a : SameRole S f A B) (g : Shift S D C p f)
    (q : ∀ t : Strip r, A=some t → t.high<C.low) : A=B := by
  cases a with
  | same => rfl
  | step j => exact congrArg some (j.recover g (q _ rfl))
end SameRole

namespace Tag
variable {a b t : Tag r}

theorem shift_back (a₀ : Room a) (q : a.owner.Before C ∨ a.owner=C)
    (g : Shift S D C p f) (m : Same S f (send C D a) b) : b=a := by
  have z : ∀ u, a.role=some u → u.high<C.low := by
    intro u e
    rcases q with t|t
    · exact (a₀.2 _ e).trans t.low
    rw [←t];exact a₀.2 _ e
  suffices h : (send C D a).role=a.role ∧ (send C D a).band=a.band ∧ b.owner=a.owner by
    obtain ⟨u,v,w⟩ := h
    have r := (real_send C D a).symm.trans m.real
    have g0 := m.role.early g (by rw [u];exact z)
    have s := u.symm.trans g0
    have t := v.symm.trans m.band
    cases a;cases b;congr <;> symm <;> assumption
  rcases q with t|t
  · rw [keep t] at m ⊢
    exact ⟨rfl,rfl,g.fixed m.owner t⟩
  rw [swap t] at m ⊢
  have o : Moved S f D b.owner := m.owner
  exact ⟨rfl,rfl,(o.unique (g.terminal_move o.mem)).trans t.symm⟩
end Tag

structure Front (C D : Cluster r 4) (k : Block) (s t : Board) : Prop where
  point : ∀ i, s.on i → i<k.P → t.on (k.φ i) ∧
    t.pos (k.φ i)=Tag.rise C D (s.pos i) ∧ t.slot (k.φ i)=s.slot i ∧
    (t.start (k.φ i) ↔ s.start i)
  leg : ∀ i, s.on i → 0< i → i<k.P → k.Leg s t i
  relay : ∀ i, s.on i → i<k.P → s.hot i → ∃ g, t.Ray (s.rho i) (s.e i) (k.φ i) g

namespace Front
variable (a : Front C D k₀ s t) (u : Visible s L) (v : Written t K)
  (w : Shift S D C p f) (m : Rename t K V S f)
include a u v w m

theorem retrieve (z : k₀.Gate s) (h : (L k₀.P).owner=C) (i : ℕ) (o : s.on i) (l : i<k₀.P) :
    V (k₀.φ i)=L i := by
  obtain ⟨y,b,_⟩ := a.point _ o l
  rw [v.at_pos _ y,u.at_pos _ o,Tag.apply_rise] at b
  have q : (L i).owner.Before C ∨ (L i).owner=C := by
    rw [←h]
    rcases u.arc o z.cut l.le with e|e
    · exact .inr (congrArg _ e)
    exact Tag.owner_le e
  have e := m _ y
  rw [Tag.unique b] at e
  exact Tag.shift_back (u.room _ o) q w e

theorem icon (z : k₀.Gate s) (h : (L k₀.P).owner=C) (i : ℕ) (o : s.on i) (l : i<k₀.P) :
    Icon s (repaint t V) i (k₀.φ i) := by
  obtain ⟨y,b,e,r⟩ := a.point _ o l
  have q := Paint.form t V
  exact ⟨y,(Paint.write y).trans ((congrArg Tag.pt (a.retrieve u v w m z h i o l)).trans
    (u.at_pos _ o).symm),(q.slot _).trans e,(q.start _).trans r⟩
end Front

#print axioms Front.icon
end
end YNext.Rates
