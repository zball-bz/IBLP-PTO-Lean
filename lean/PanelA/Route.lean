import PanelA.Rays

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! The purely numerical part of a marked route. A positive entry
is a physical point. A hot exit, including at the last point, may
require an additional relay graph in the set component. -/
theorem size_def : DefArrow size := lift_def _
theorem act_def : DefBinary act := lift₂_def _
theorem take_def : DefBinary take := lift₂_def _
theorem drop_def : DefArrow drop := lift_def _
theorem normalize_def : DefArrow normalize := lift_def _

def occurs (A : World) (i l : A.N) := ∃ j, j<len A l ∧ nth A l j=i
theorem occurs_def {Γ : Context} {i l : Value Γ} (h0 : Term Γ i) (h1 : Term Γ l) :
    Def Γ (fun A w => occurs A (i A w) (l A w)) := by
  unfold occurs
  route_form

structure Stem (A : World) (s : A.N) : Prop where
  bounded : ∀ i, on A s i → i≤size A (raw A s)
  root : on A s 0
  top : on A s (tip A s)
  max : ∀ i, on A s i → i≤tip A s
  parent : ∀ i, on A s i → 0 < i → edge A s (q A s i) i
  tight : ∀ i j x, edge A s i j → on A s x → x<j → x ≤ i
  first : slot A s 0=0
  follow : ∀ i j, edge A s i j → slot A s j=0 ∨ slot A s j=A.raw.S (slot A s i)
  begins : ∀ i, on A s i → start A s i → slot A s i=0

theorem Stem_iff {A : World} {s : A.N} : Stem A s ↔
    (∀ i, on A s i → i≤size A (raw A s)) ∧
    (on A s 0) ∧
    (on A s (tip A s)) ∧
    (∀ i, on A s i → i≤tip A s) ∧
    (∀ i, on A s i → 0 < i → edge A s (q A s i) i) ∧
    (∀ i j x, edge A s i j → on A s x → x<j → x ≤ i) ∧
    (slot A s 0=0) ∧
    (∀ i j, edge A s i j → slot A s j=0 ∨ slot A s j=A.raw.S (slot A s i)) ∧
    (∀ i, on A s i → start A s i → slot A s i=0) := by
  constructor
  · intro t;exact ⟨t.bounded,t.root,t.top,t.max,t.parent,t.tight,t.first,t.follow,t.begins⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩

theorem Stem_def {Γ : Context} {s : Value Γ} (h0 : Term Γ s) :
    Def Γ (fun A w => Stem A (s A w)) := by
  simp only [Stem_iff]
  route_form

structure Hot (A : World) (s b : A.N) : Prop where
  source : edge A s (p A s b) (e A s b)
  opens : ∃ i, on A s i ∧ e A s b < i ∧ i≤b ∧ start A s i
  boundary : slot A s (e A s b)=0
  cont : ¬start A s b
  stack : closed A s (rho A s b) b

theorem Hot_iff {A : World} {s b : A.N} : Hot A s b ↔
    (edge A s (p A s b) (e A s b)) ∧
    (∃ i, on A s i ∧ e A s b < i ∧ i≤b ∧ start A s i) ∧
    (slot A s (e A s b)=0) ∧
    (¬start A s b) ∧
    (closed A s (rho A s b) b) := by
  constructor
  · intro t;exact ⟨t.source,t.opens,t.boundary,t.cont,t.stack⟩
  rintro ⟨v0,v1,v2,v3,v4⟩
  exact ⟨v0,v1,v2,v3,v4⟩

theorem Hot_def {Γ : Context} {s b : Value Γ} (h0 : Term Γ s) (h1 : Term Γ b) :
    Def Γ (fun A w => Hot A (s A w) (b A w)) := by
  simp only [Hot_iff]
  route_form

structure Route (A : World) (s : A.N) : Prop where
  stem : Stem A s
  link : ∀ i, on A s i → hot A s i → Hot A s i
  next : ∀ i j, edge A s i j → hot A s i → p A s j=rho A s i ∧ slot A s j=0

theorem Route_iff {A : World} {s : A.N} : Route A s ↔
    (Stem A s) ∧
    (∀ i, on A s i → hot A s i → Hot A s i) ∧
    (∀ i j, edge A s i j → hot A s i → p A s j=rho A s i ∧ slot A s j=0) := by
  constructor
  · intro t;exact ⟨t.stem,t.link,t.next⟩
  rintro ⟨v0,v1,v2⟩
  exact ⟨v0,v1,v2⟩

theorem Route_def {Γ : Context} {s : Value Γ} (h0 : Term Γ s) :
    Def Γ (fun A w => Route A (s A w)) := by
  simp only [Route_iff]
  route_form

def Covers (A : World) (s : A.N) :=
  ∀ i v x, on A s i → 0<v → i≤v → v≤size A (raw A s) →
    occurs A x (pts A (row A (raw A s) v)) → x < i → on A s x

theorem Covers_def {Γ : Context} {s : Value Γ} (h0 : Term Γ s) :
    Def Γ (fun A w => Covers A (s A w)) := by
  unfold Covers
  route_form

#print axioms Route_def
#print axioms Covers_def

end
end GapStudy.ThreeSort.Local.Arith.Moves
