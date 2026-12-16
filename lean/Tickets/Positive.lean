import Tickets.Rules

/-! A record is trustworthy if every use after a strict return, with
the saved length restored, rules out an actual positive challenge.
This is a well-founded definition on the ordinal height, including
when two definitions refer to each other through their parameters. -/
namespace GapStudy.Refutation.Storage
open Scale Supplies
variable {C : Scale} {S : Supplies C} {H : Clock C}
  (B : Storage S H) {w v u : C.G.W} {m : ℕ}

def smaller (H : Clock C) (v w : C.G.W) := H.height v < H.height w
theorem ranked (H : Clock C) : WellFounded (smaller H) := InvImage.wf H.height Ordinal.lt_wf

def step (w : C.G.W) (P : ∀ v, smaller H v w → S.Fact v → Prop) (a : S.Fact w) :=
  B.basic a ∨ ∃ u, ∃ q : S.Request u, B.saved q a ∧
    ∀ ⦃v⦄ (f : C.G.Hom u v), C.pay u ≤ C.pay v → ∀ l : smaller H v w,
      ¬ B.rights.attack (P v l) (q.map f)

noncomputable def pos (w : C.G.W) : S.Fact w → Prop :=
  (ranked H).fix (C:=fun w => S.Fact w → Prop) B.step w

def safe (w : C.G.W) (q : S.Request u) :=
  ∀ ⦃v⦄ (f : C.G.Hom u v), C.pay u ≤ C.pay v → H.height v < H.height w →
    ¬ B.rights.attack (B.pos v) (q.map f)

theorem pos_iff (a : S.Fact w) :
    B.pos w a ↔ B.basic a ∨ ∃ u, ∃ q : S.Request u, B.saved q a ∧ B.safe w q := by
  unfold pos
  rw [WellFounded.fix_eq]
  exact Iff.rfl

variable {B}

theorem carries (w v : C.G.W) : B.Lift (B.pos w) (B.pos v) := by
  intro a b t e
  rw [pos_iff] at e ⊢
  rcases e with h|⟨u,o,h,d⟩
  · exact .inl (t.basic h)
  obtain ⟨z,f,k,l⟩ := t.copy o h
  refine .inr ⟨z,_,l,?_⟩
  intro t' g j p
  have n := d (C.G.comp f g) (k.trans j) (p.trans_le t.le)
  rwa [Request.map_comp] at n

theorem Moves.send (h : B.Moves m) (f : C.G.Hom w v) {a : S.Fact w} (p : B.pos w a) :
    B.pos v (a.map f) := carries _ _ (h.pass f a) p

theorem Moves.open_record (h : B.Moves m) (q : S.Request w) (e : B.rights.allowed m q)
    (p : B.pos w q.public) : ¬ B.rights.attack (B.pos w) q := by
  intro b
  rcases (B.pos_iff _).mp p with a|⟨u,o,a,t⟩
  · exact h.exclusive q e a
  obtain ⟨z,f,g,l,d⟩ := h.resume o q e a
  exact t f g l (d _ _ (carries w z) b)

theorem Moves.record (h : B.Moves m) (b : ℕ) :
    ∃ d, ∀ ⦃w⦄ (q : S.Request w), B.rights.allowed m q → d ≤ C.pay w →
      (∀ ⦃v⦄ (f : C.G.Hom w v), b ≤ C.pay v → ¬ B.rights.attack (B.pos v) (q.map f)) →
      ∃ v, ∃ g : C.G.Hom w v, b ≤ C.pay v ∧ B.pos v (q.public.map g) := by
  obtain ⟨d,j⟩ := h.save b
  refine ⟨d,?_⟩
  intro w q e l z
  obtain ⟨u,f,p,v,g,t,a⟩ := j q e l
  refine ⟨v,g,t,(B.pos_iff _).mpr (.inr ⟨u,q.map f,a,?_⟩)⟩
  intro c k n _
  have h' := z (C.G.comp f k) (p.trans n)
  rwa [Request.map_comp] at h'

variable (B)
def ledger (h : B.Moves m) : Ledger C where
  R := S.R
  F := S.F
  real := S.real
  fam := S.fam
  lower := ⟨fun {w} n X => B.pos w (.member n X), fun _ _ f {_ _} t => h.send f t⟩
  upper := ⟨fun {w} X F => B.pos w (.element X F), fun _ _ f {_ _} t => h.send f t⟩

def system (h : B.Moves m) : System (B.ledger h) where
  K := ⟨S.M,fun d {_} a => B.rights.ok d a.1 a.2,fun p {w} a => B.pos w (.gate p a.1 a.2)⟩
  cmd := fun k p {w} a => B.pos w (.command k p a)

#print axioms pos_iff
#print axioms Moves.record
#print axioms Moves.open_record
end GapStudy.Refutation.Storage
