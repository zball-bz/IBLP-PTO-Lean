import Tickets.Positive

/-! The four interfaces to the logical argument follow from the same
storage and return laws. -/
namespace GapStudy.Refutation
open Scale Supplies ThreeSort
variable {C : Scale} {S : Supplies C} {H : Clock C}

structure Allocate (R : Rights S) (m : ℕ) : Prop where
  mark {d e w} {t : S.M.D w} {a : S.Args w} : R.ok d t a → e ≤ d → R.ok e t a
  newN {d w} {t : S.M.D w} {a : S.Args w} : R.ok d t a → ∀ n, R.ok d t (a.number n)
  newR {d w} {t : S.M.D w} {a : S.Args w} : R.ok d t a → ∀ z, R.ok d t (a.real z)
  keep {d w v} (f : C.G.Hom w v) {t : S.M.D w} {a : S.Args w} :
    R.ok d t a → R.ok d (S.M.map f t) (S.act f a)
  prepare : ∀ d b, ∃ k, ∀ ⦃w⦄ (a : S.Args w), k ≤ C.pay w →
    ∃ v, ∃ f : C.G.Hom w v, b ≤ C.pay v ∧ ∃ z, R.ok d z (S.act f a)
  nMake (k p) : p.depth ≤ m → ∀ b, ∃ d, ∀ ⦃w⦄ (a : S.Args w), d ≤ C.pay w →
    ∃ v, ∃ f : C.G.Hom w v, b ≤ C.pay v ∧ ∃ x : S.R.D v, ∀ ⦃u⦄ (g : C.G.Hom v u) (n : ℕ),
      R.nums k p (S.R.map g x) ((S.act g (S.act f a)).number n)
  rMake (k p) : p.depth ≤ m → ∀ b, ∃ d, ∀ ⦃w⦄ (a : S.Args w), d ≤ C.pay w →
    ∃ v, ∃ f : C.G.Hom w v, b ≤ C.pay v ∧ ∃ x : S.F.D v, ∀ ⦃u⦄ (g : C.G.Hom v u) (z : S.R.D u),
      R.sets k p (S.F.map g x) ((S.act g (S.act f a)).real z)

namespace Storage
variable {B : Storage S H} {m : ℕ} {w v : C.G.W} (h : B.Moves m)

theorem Moves.gate_eq (p : Gate) (t : S.M.D w) (a : S.Args w) :
    (B.system h).K.pos p (w:=w) (t,a) ↔ Rights.atom (B.pos w) p t a := by
  cases p <;> exact Iff.rfl

theorem Moves.inputs_eq (p : Gate) (t : S.M.D w) (a : S.Args w) :
    (B.system h).K.challenge p (w:=w) (t,a) ↔ B.rights.attack (B.pos w) (.gate p t a) := by
  cases p with
  | nand p q => exact and_congr (h.gate_eq p t a) (h.gate_eq q t a)
  | bar k p => cases k <;> exact exists_congr fun _ => h.gate_eq _ _ _
  | _ => exact Iff.rfl

theorem Moves.pos_eq (p : Body) (a : S.Args w) :
    (B.system h).proof p a ↔ B.rights.positive (B.pos w) p a := by
  cases p with
  | base => exact exists_congr fun _ => and_congr Iff.rfl (h.gate_eq _ _ _)
  | pi => exact Iff.rfl

theorem Moves.trial_eq (k : ℕ) (p : Body) (a : S.Args w) :
    (B.system h).challenge k p a ↔ B.rights.trial (B.pos w) k p a :=
  exists_congr fun _ => h.pos_eq _ _

theorem Moves.gate_keep (p : Gate) :
    Persists (B.system h).K.input ((B.system h).K.pos p) := by
  intro w v f a s
  cases p with
  | eq | rel => exact s
  | mem => exact (B.ledger h).lower.keep f s
  | elem => exact (B.ledger h).upper.keep f s
  | _ => exact h.send f (a:=.gate _ a.1 a.2) s

theorem Moves.gate_duel (p : Gate) (l : 0 < p.depth) :
    Duel C (A:=(B.system h).K.input) ((B.system h).K.ok p.depth)
      ((B.system h).K.pos p) ((B.system h).K.challenge p) := by
  have e (w) (a : S.M.D w × S.Args w) :
      (B.system h).K.pos p (w:=w) a ↔ B.pos w (.gate p a.1 a.2) := by
    cases p <;> first | exact Iff.rfl | cases l
  constructor
  · intro w a b c t
    exact h.open_record (.gate p a.1 a.2) ⟨l,b⟩ ((e _ _).mp c) ((h.inputs_eq _ _ _).mp t)
  intro b
  obtain ⟨d,u⟩ := h.record b
  refine ⟨d,?_⟩
  intro w a r t z
  obtain ⟨v,f,g,j⟩ := u (.gate p a.1 a.2) ⟨l,r⟩ t
    (fun _ f y k => z f y ((h.inputs_eq _ _ _).mpr k))
  exact ⟨v,f,g,(e v (S.M.map f a.1,S.act f a.2)).mpr j⟩

theorem Moves.works (d : Allocate B.rights m) : (B.system h).Works m := by
  refine ⟨⟨?_,?_,?_,d.prepare,?_,h.gate_keep,h.gate_duel⟩,?_,?_⟩
  · exact fun {_ _ _ _} h => d.mark h
  · exact fun {_ _ _} h => d.newN h
  · exact fun {_ _ _} h => d.newR h
  · exact fun _ _ _ f {_} b => d.keep f b
  · exact fun k p _ _ _ f {a} b => h.send f (a:=.command k p a) b
  intro k p a
  constructor
  · intro w x _ b t
    exact h.open_record (.command k p x) a b ((h.trial_eq k p x).mp t)
  intro b
  obtain ⟨n,u⟩ := h.record b
  exact ⟨n,fun _ x _ t z => u (.command k p x) a t
    (fun _ f y q => z f y ((h.trial_eq k p _).mpr q))⟩

def declarations (d : Allocate B.rights m) : Declares (B.system h) m where
  nAuth k p := fun {_} a => B.rights.nums k p a.1 a.2
  rAuth k p := fun {_} a => B.rights.sets k p a.1 a.2
  nMake := d.nMake
  rMake := d.rMake
  nValid k p l := by
    constructor
    · intro w a b c t
      exact h.open_record (.nums k p a.1 a.2) ⟨l,b⟩ c ((h.trial_eq k p a.2).mp t)
    intro b
    obtain ⟨n,u⟩ := h.record b
    exact ⟨n,fun _ a v t z => u (.nums k p a.1 a.2) ⟨l,v⟩ t
      (fun _ f y q => z f y ((h.trial_eq k p _).mpr q))⟩
  rValid k p l := by
    constructor
    · intro w a b c t
      exact h.open_record (.sets k p a.1 a.2) ⟨l,b⟩ c ((h.trial_eq k p a.2).mp t)
    intro b
    obtain ⟨n,u⟩ := h.record b
    exact ⟨n,fun _ a v t z => u (.sets k p a.1 a.2) ⟨l,v⟩ t
      (fun _ f y q => z f y ((h.trial_eq k p _).mpr q))⟩

#print axioms Moves.works
#print axioms declarations
end Storage
end GapStudy.Refutation
