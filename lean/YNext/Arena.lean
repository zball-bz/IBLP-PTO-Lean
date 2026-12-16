import YNext.Grades

/-! A grade-indexed version of the extension game. The move using a
supplier must have smaller grade. A renaming may leave the grade
unchanged, so its closure is included in the greatest fixed point at
the current grade. -/
namespace YNext.Priced
open OneY.PairPTO
variable {r H k i j l n m : ℕ}
variable {p q w : Fee r H} {x y z a b c : Name r H}
variable {f g : Name r H → Name r H} {S T : Finset (Name r H)}


structure Arena (r H : ℕ) where
  State : Type
  Request : Type
  ready : Grade r H → State → Prop
  change : Grade r H → State → Grade r H → State → Prop
  query : Grade r H → State → Grade r H → State → Request → Prop
  reply : Grade r H → State → Grade r H → State → Request → State → Prop
  smaller : ∀ {u s v t a}, ready u s → query u s v t a → v.earlier u
  monotone : ∀ {u s v t}, ready u s → change u s v t → v.height≤u.height

namespace Arena
variable (A : Arena r H)
variable {u v : Grade r H} {s t : A.State} {q : A.Request}

def Run (u : Grade r H) (rec : ∀ v : Grade r H, v.earlier u → A.State → Prop)
    (P : A.State → Prop) (s : A.State) :=
  A.ready u s ∧
  (∀ v t, A.change u s v t → (v=u ∧ P t) ∨ ∃ h : v.earlier u, rec v h t) ∧
  ∀ v t q, A.query u s v t q → ∀ h : v.earlier u, rec v h t →
    ∃ z, A.reply u s v t q z ∧ P z

def clause (u : Grade r H) (rec : ∀ v : Grade r H, v.earlier u → A.State → Prop) (s : A.State) :=
  ∃ P, P s ∧ ∀ z, P z → A.Run u rec P z

noncomputable def Win : Grade r H → A.State → Prop :=
  (Grade.wf r H).fix (C:=fun _ => A.State→Prop) A.clause

theorem iff_win : A.Win u s ↔ ∃ P, P s ∧ ∀ z, P z → A.Run u (fun v _ => A.Win v) P z := by
  unfold Win
  conv => lhs;rw [WellFounded.fix_eq]
  rfl

variable {A}
namespace Win

theorem live (e : A.Win u s) : A.ready u s := by
  obtain ⟨P,p,f⟩ := (A.iff_win).mp e
  exact (f _ p).1

theorem shift (e : A.Win u s) (d : A.change u s v t) : A.Win v t := by
  obtain ⟨P,p,f⟩ := (A.iff_win).mp e
  rcases (f _ p).2.1 v t d with ⟨rfl,h⟩|⟨_,w⟩
  · exact A.iff_win.mpr ⟨P,h,f⟩
  exact w

theorem answer (e : A.Win u s) (d : A.query u s v t q) (h : A.Win v t) :
    ∃ z, A.reply u s v t q z ∧ A.Win u z := by
  obtain ⟨P,p,f⟩ := (A.iff_win).mp e
  obtain ⟨z,r,a⟩ := (f _ p).2.2 _ _ _ d (A.smaller (f _ p).1 d) h
  exact ⟨_,r,A.iff_win.mpr ⟨P,a,f⟩⟩

end Win

/-- The argument for a particular position may reuse previously won
states at the same grade as well as its own invariant. -/
theorem establish (P : A.State→Prop)
    (safe : ∀ {s}, P s → A.ready u s)
    (move : ∀ {s}, P s → ∀ {v t}, A.change u s v t → (v=u ∧ P t) ∨ A.Win v t)
    (ask : ∀ {s}, P s → ∀ {v t q}, A.query u s v t q → A.Win v t →
      ∃ z, A.reply u s v t q z ∧ (P z ∨ A.Win u z))
    (start : P s) : A.Win u s := by
  refine A.iff_win.mpr ⟨fun z => P z ∨ A.Win u z,.inl start,?_⟩
  intro z g
  have a : A.ready u z := g.elim (fun x => safe x) (fun w => w.live)
  refine ⟨a,?_,?_⟩
  · intro v t d
    have e := g.elim (fun x => move x d) (fun w => .inr (w.shift d))
    rcases e with ⟨rfl,p⟩|w
    · exact .inl ⟨rfl,.inl p⟩
    rcases Grade.total v u with l|rfl|l
    · exact .inr ⟨l,w⟩
    · exact .inl ⟨rfl,.inr w⟩
    exact ((Grade.ordered l).not_ge (A.monotone a d)).elim
  intro v t q d _ w
  rcases g with p|p
  · exact ask p d w
  obtain ⟨x,b,h⟩ := p.answer d w
  exact ⟨_,b,.inr h⟩

theorem build (P : Grade r H → A.State→Prop)
    (safe : ∀ {u s}, P u s → A.ready u s)
    (move : ∀ {u s}, P u s → ∀ {v t}, A.change u s v t → P v t ∨ A.Win v t)
    (ask : ∀ {u s}, P u s → ∀ {v t q}, A.query u s v t q → A.Win v t →
      ∃ z, A.reply u s v t q z ∧ (P u z ∨ A.Win u z))
    (start : P u s) : A.Win u s := by
  induction u using (Grade.wf r H).induction generalizing s with
  | h u ih =>
    refine establish (P u) (fun z => safe z) ?_ (fun z => ask z) start
    intro s e v t d
    rcases move e d with p|w
    · rcases Grade.total v u with l|rfl|l
      · exact .inr (ih v l p)
      · exact .inl ⟨rfl,p⟩
      exact ((Grade.ordered l).not_ge (A.monotone (safe e) d)).elim
    exact .inr w

#print axioms build
end Arena
end YNext.Priced
