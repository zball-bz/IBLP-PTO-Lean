import PanelA.Carry

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! The terminal choice may be changed and a pending link may be
deleted or lowered to an earlier closed destination. The entire raw
table, including unused branches, is preserved. -/
variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

structure Common (A : World) (s t n : A.N) : Prop where
  rows : ∀ i, 0 < i → i≤n → row A (raw A s) i=row A (raw A t) i
  marked : ∀ i, i≤n → (on A s i ↔ on A t i)
  before : ∀ i, i<n → Identical A s t i

theorem Common_iff {A : World} {s t n : A.N} : Common A s t n ↔
    (∀ i, 0 < i → i≤n → row A (raw A s) i=row A (raw A t) i) ∧
    (∀ i, i≤n → (on A s i ↔ on A t i)) ∧
    (∀ i, i<n → Identical A s t i) := by
  constructor
  · intro t;exact ⟨t.rows,t.marked,t.before⟩
  rintro ⟨v0,v1,v2⟩
  exact ⟨v0,v1,v2⟩

theorem Common_def {Γ : Context} {s t n : Value Γ} (h0 : Term Γ s) (h1 : Term Γ t) (h2 : Term Γ n) :
    Def Γ (fun A w => Common A (s A w) (t A w) (n A w)) := by
  simp only [Common_iff]
  route_form

structure Agrees (A : World) (s t n : A.N) : Prop where
  rows : ∀ i, 0 < i → i<n → row A (raw A s) i=row A (raw A t) i
  before : ∀ i, i<n → Identical A s t i

theorem Agrees_iff {A : World} {s t n : A.N} : Agrees A s t n ↔
    (∀ i, 0 < i → i<n → row A (raw A s) i=row A (raw A t) i) ∧
    (∀ i, i<n → Identical A s t i) := by
  constructor
  · intro t;exact ⟨t.rows,t.before⟩
  rintro ⟨v0,v1⟩
  exact ⟨v0,v1⟩

theorem Agrees_def {Γ : Context} {s t n : Value Γ} (h0 : Term Γ s) (h1 : Term Γ t) (h2 : Term Γ n) :
    Def Γ (fun A w => Agrees A (s A w) (t A w) (n A w)) := by
  simp only [Agrees_iff]
  route_form

def Change (A : World) (s t i : A.N) :=
  (slot A t i=slot A s i ∧ (start A t i ↔ start A s i)) ∨
  (slot A s i≠0 ∧ slot A t i=0 ∧ ¬hot A t i) ∨
  (slot A s i=0 ∧ slot A t i=0 ∧ start A t i ∧ ¬hot A t i)
theorem Change_def {Γ : Context} {s t i : Value Γ} (h0 : Term Γ s) (h1 : Term Γ t) (h2 : Term Γ i) :
    Def Γ (fun A w => Change A (s A w) (t A w) (i A w)) := by
  unfold Change
  route_form

structure Tail (A : World) (s t i : A.N) : Prop where
  change : Change A s t i
  pending : hot A t i → hot A s i ∧ closed A s (rho A t i) i

theorem Tail_iff {A : World} {s t i : A.N} : Tail A s t i ↔
    (Change A s t i) ∧
    (hot A t i → hot A s i ∧ closed A s (rho A t i) i) := by
  constructor
  · intro t;exact ⟨t.change,t.pending⟩
  rintro ⟨v0,v1⟩
  exact ⟨v0,v1⟩

theorem Tail_def {Γ : Context} {s t i : Value Γ} (h0 : Term Γ s) (h1 : Term Γ t) (h2 : Term Γ i) :
    Def Γ (fun A w => Tail A (s A w) (t A w) (i A w)) := by
  simp only [Tail_iff]
  route_form

structure Prune (A : World) (s t : A.N) : Prop where
  raw : raw A t=raw A s
  common : Common A s t (tip A t)
  endAt : on A s (tip A t)
  bounds : ∀ i, on A t i → i≤tip A t
  tail : Tail A s t (tip A t)

theorem Prune_iff {A : World} {s t : A.N} : Prune A s t ↔
    (raw A t=raw A s) ∧
    (Common A s t (tip A t)) ∧
    (on A s (tip A t)) ∧
    (∀ i, on A t i → i≤tip A t) ∧
    (Tail A s t (tip A t)) := by
  constructor
  · intro t;exact ⟨t.raw,t.common,t.endAt,t.bounds,t.tail⟩
  rintro ⟨v0,v1,v2,v3,v4⟩
  exact ⟨v0,v1,v2,v3,v4⟩

theorem Prune_def {Γ : Context} {s t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ t) :
    Def Γ (fun A w => Prune A (s A w) (t A w)) := by
  simp only [Prune_iff]
  route_form

def Blue (A : World) (s k t : A.N) :=
  ∀ i, on A s i → 0 < i → slot A s i≠0 → midLen A k s t i=0
theorem Blue_def {Γ : Context} {s k t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ k) (h2 : Term Γ t) :
    Def Γ (fun A w => Blue A (s A w) (k A w) (t A w)) := by
  unfold Blue
  route_form


theorem Change.first (d : Change A s t i) (z : slot A s i=0) : slot A t i=0 := by
  rcases d with ⟨u,_⟩|⟨_,u,_⟩|⟨_,u,_⟩
  · exact u.trans z
  · exact u
  exact u

theorem Change.keep (d : Change A s t i) (q : start A s i → slot A s i=0)
    (h : start A s i) : start A t i := by
  rcases d with ⟨_,u⟩|⟨u,_⟩|⟨_,_,u,_⟩
  · exact u.mpr h
  · exact (u (q h)).elim
  exact u

theorem Change.active (d : Change A s t i) (z : hot A t i) :
    slot A t i=slot A s i ∧ (start A t i ↔ start A s i) :=
  d.resolve_right (by rintro (h|h);exact h.2.2 z;exact h.2.2.2 z)

theorem Change.begins (d : Change A s t i) (n : start A s i → slot A s i=0)
    (u : start A t i) : slot A t i=0 := by
  rcases d with ⟨e,h⟩|⟨_,a,_⟩|⟨_,a,_⟩
  · exact e.trans (n (h.mp u))
  · exact a
  exact a

theorem Common.edges (h : Common A s t n) (g : edge A s i j) (e : j≤n) : edge A t i j := by
  refine ⟨(h.marked _ (g.lt.le.trans e)).mp g.left,(h.marked _ e).mp g.right,g.lt,?_⟩
  rw [q,←h.rows _ ((zero_bound _ _).trans_lt g.lt) e];exact g.qeq

theorem Common.agree (h : Common A s t n) : Agrees A s t n :=
  ⟨fun _ p l => h.rows _ p l.le,h.before⟩

theorem Agrees.common (h : Agrees A s t n) (l : i<n) : Common A s t i :=
  ⟨fun _ p b => h.rows _ p (b.trans_lt l),fun _ b => (h.before _ (b.trans_lt l)).on,
    fun _ b => h.before _ (b.trans l)⟩

#print axioms Prune_def
#print axioms Change.first

end
end GapStudy.ThreeSort.Local.Arith.Moves
