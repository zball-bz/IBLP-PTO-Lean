import PanelA.Gate

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Projection of trial data to the numerical domain. The omitted
clauses (equality of positions and relays, restrictions and evaluations)
are genuine set formulas, not extra primitive numerical predicates.
The physical Hit data are consequences of reachability, proved at
the standard numbers using the original block theorem. -/
structure Icon (A : World) (s t i j : A.N) : Prop where
  marked : on A t j
  slot : slot A t j=slot A s i
  start : start A t j ↔ start A s i

theorem Icon_iff {A : World} {s t i j : A.N} : Icon A s t i j ↔
    (on A t j) ∧
    (slot A t j=slot A s i) ∧
    (start A t j ↔ start A s i) := by
  constructor
  · intro t;exact ⟨t.marked,t.slot,t.start⟩
  rintro ⟨v0,v1,v2⟩
  exact ⟨v0,v1,v2⟩

theorem Icon_def {Γ : Context} {s t i j : Value Γ} (h0 : Term Γ s) (h1 : Term Γ t) (h2 : Term Γ i) (h3 : Term Γ j) :
    Def Γ (fun A w => Icon A (s A w) (t A w) (i A w) (j A w)) := by
  simp only [Icon_iff]
  route_form

def shut (A : World) (t x y : A.N) :=
  ∀ z, on A t z → x<z → z≤y → ¬start A t z
theorem shut_def {Γ : Context} {t x y : Value Γ} (h0 : Term Γ t) (h1 : Term Γ x) (h2 : Term Γ y) :
    Def Γ (fun A w => shut A (t A w) (x A w) (y A w)) := by
  unfold shut
  route_form

structure Leg (A : World) (k s t j : A.N) : Prop where
  first : slot A s j=0 → slot A t (part A k s t j 1)=0
  cont : ¬start A s j → shut A t (φ A k (q A s j)) (φ A k j)
  fixed : j<P A k → j≤base A k → part A k s t j 1=j

theorem Leg_iff {A : World} {k s t j : A.N} : Leg A k s t j ↔
    (slot A s j=0 → slot A t (part A k s t j 1)=0) ∧
    (¬start A s j → shut A t (φ A k (q A s j)) (φ A k j)) ∧
    (j<P A k → j≤base A k → part A k s t j 1=j) := by
  constructor
  · intro t;exact ⟨t.first,t.cont,t.fixed⟩
  rintro ⟨v0,v1,v2⟩
  exact ⟨v0,v1,v2⟩

theorem Leg_def {Γ : Context} {k s t j : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ j) :
    Def Γ (fun A w => Leg A (k A w) (s A w) (t A w) (j A w)) := by
  simp only [Leg_iff]
  route_form

def Rejoin (A : World) (k s t i : A.N) :=
  Ray A t (rho A s i) (e A s i) (φ A k i)
theorem Rejoin_def {Γ : Context} {k s t i : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ i) :
    Def Γ (fun A w => Rejoin A (k A w) (s A w) (t A w) (i A w)) := by
  unfold Rejoin
  route_form

structure LowSide (A : World) (k s t : A.N) : Prop where
  point : ∀ i, on A s i → i<P A k → Icon A s t i (φ A k i)
  leg : ∀ j, on A s j → 0<j → j<P A k → Leg A k s t j
  relay : ∀ i, on A s i → i<P A k → hot A s i → Rejoin A k s t i

theorem LowSide_iff {A : World} {k s t : A.N} : LowSide A k s t ↔
    (∀ i, on A s i → i<P A k → Icon A s t i (φ A k i)) ∧
    (∀ j, on A s j → 0<j → j<P A k → Leg A k s t j) ∧
    (∀ i, on A s i → i<P A k → hot A s i → Rejoin A k s t i) := by
  constructor
  · intro t;exact ⟨t.point,t.leg,t.relay⟩
  rintro ⟨v0,v1,v2⟩
  exact ⟨v0,v1,v2⟩

theorem LowSide_def {Γ : Context} {k s t : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) :
    Def Γ (fun A w => LowSide A (k A w) (s A w) (t A w)) := by
  simp only [LowSide_iff]
  route_form

structure Supply (A : World) (k s u : A.N) : Prop where
  low : LowSide A k s u
  raw : raw A u=Q A k
  endAt : tip A u=φ A k (q A s (P A k))
  pending : hot A u (tip A u) ↔ hot A s (q A s (P A k))
  dest : hot A u (tip A u) → rho A u (tip A u)=rho A s (q A s (P A k))

theorem Supply_iff {A : World} {k s u : A.N} : Supply A k s u ↔
    (LowSide A k s u) ∧
    (raw A u=Q A k) ∧
    (tip A u=φ A k (q A s (P A k))) ∧
    (hot A u (tip A u) ↔ hot A s (q A s (P A k))) ∧
    (hot A u (tip A u) → rho A u (tip A u)=rho A s (q A s (P A k))) := by
  constructor
  · intro t;exact ⟨t.low,t.raw,t.endAt,t.pending,t.dest⟩
  rintro ⟨v0,v1,v2,v3,v4⟩
  exact ⟨v0,v1,v2,v3,v4⟩

theorem Supply_def {Γ : Context} {k s u : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ u) :
    Def Γ (fun A w => Supply A (k A w) (s A w) (u A w)) := by
  simp only [Supply_iff]
  route_form

structure RunHot (A : World) (k s t i : A.N) : Prop where
  wide : width A k s t i=0 ∨ width A k s t i=len A (pad A k i)
  on : ∀ j, j≤width A k s t i → on A t (φ A k i+j)
  new : ∀ j, 0<j → j≤width A k s t i → ¬start A t (φ A k i+j) ∧ slot A t (φ A k i+j)=slot A t (side A k i j)
  active : ∀ j, j≤width A k s t i → (hot A t (φ A k i+j) ↔ slot A t (side A k i (j+1))=0)
  head : ∀ j, j≤width A k s t i → hot A t (φ A k i+j) → (j<width A k s t i → rho A t (φ A k i+j)=side A k i (j+1)) ∧ (j=width A k s t i → rho A t (φ A k i+j)=φ A k (rho A s i))

theorem RunHot_iff {A : World} {k s t i : A.N} : RunHot A k s t i ↔
    (width A k s t i=0 ∨ width A k s t i=len A (pad A k i)) ∧
    (∀ j, j≤width A k s t i → on A t (φ A k i+j)) ∧
    (∀ j, 0<j → j≤width A k s t i → ¬start A t (φ A k i+j) ∧ slot A t (φ A k i+j)=slot A t (side A k i j)) ∧
    (∀ j, j≤width A k s t i → (hot A t (φ A k i+j) ↔ slot A t (side A k i (j+1))=0)) ∧
    (∀ j, j≤width A k s t i → hot A t (φ A k i+j) → (j<width A k s t i → rho A t (φ A k i+j)=side A k i (j+1)) ∧ (j=width A k s t i → rho A t (φ A k i+j)=φ A k (rho A s i))) := by
  constructor
  · intro t;exact ⟨t.wide,t.on,t.new,t.active,t.head⟩
  rintro ⟨v0,v1,v2,v3,v4⟩
  exact ⟨v0,v1,v2,v3,v4⟩

theorem RunHot_def {Γ : Context} {k s t i : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ i) :
    Def Γ (fun A w => RunHot A (k A w) (s A w) (t A w) (i A w)) := by
  simp only [RunHot_iff]
  route_form

structure Track (A : World) (k s t : A.N) : Prop where
  low : LowSide A k s t
  raw : raw A t=done A k (size A (raw A s))
  high : ∀ i, on A s i → P A k ≤ i → Icon A s t i (φ A k i)
  move : ∀ j, on A s j → P A k≤j → Leg A k s t j
  root : q A t (φ A k (P A k))=φ A k (q A s (P A k))
  pass : ∀ i, on A s i → P A k ≤ i → hot A s i → RunHot A k s t i
  idle : ∀ i, on A s i → P A k ≤ i → ¬hot A s i → ¬hot A t (φ A k i)
  attachTo : ∀ i j, edge A s i j → P A k ≤ i → q A t (φ A k j)=φ A k i+width A k s t i
  tip : tip A t=φ A k (tip A s)+width A k s t (tip A s)

theorem Track_iff {A : World} {k s t : A.N} : Track A k s t ↔
    (LowSide A k s t) ∧
    (raw A t=done A k (size A (raw A s))) ∧
    (∀ i, on A s i → P A k ≤ i → Icon A s t i (φ A k i)) ∧
    (∀ j, on A s j → P A k≤j → Leg A k s t j) ∧
    (q A t (φ A k (P A k))=φ A k (q A s (P A k))) ∧
    (∀ i, on A s i → P A k ≤ i → hot A s i → RunHot A k s t i) ∧
    (∀ i, on A s i → P A k ≤ i → ¬hot A s i → ¬hot A t (φ A k i)) ∧
    (∀ i j, edge A s i j → P A k ≤ i → q A t (φ A k j)=φ A k i+width A k s t i) ∧
    (tip A t=φ A k (tip A s)+width A k s t (tip A s)) := by
  constructor
  · intro t;exact ⟨t.low,t.raw,t.high,t.move,t.root,t.pass,t.idle,t.attachTo,t.tip⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩

theorem Track_def {Γ : Context} {k s t : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) :
    Def Γ (fun A w => Track A (k A w) (s A w) (t A w)) := by
  simp only [Track_iff]
  route_form

structure Reply (A : World) (s k t : A.N) : Prop where
  track : Track A k s t
  src : Live A s
  out : Live A t
  gate : Gate A k s

theorem Reply_iff {A : World} {s k t : A.N} : Reply A s k t ↔
    (Track A k s t) ∧
    (Live A s) ∧
    (Live A t) ∧
    (Gate A k s) := by
  constructor
  · intro t;exact ⟨t.track,t.src,t.out,t.gate⟩
  rintro ⟨v0,v1,v2,v3⟩
  exact ⟨v0,v1,v2,v3⟩

theorem Reply_def {Γ : Context} {s k t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ k) (h2 : Term Γ t) :
    Def Γ (fun A w => Reply A (s A w) (k A w) (t A w)) := by
  simp only [Reply_iff]
  route_form

#print axioms Reply_def
#print axioms Supply_def

end
end GapStudy.ThreeSort.Local.Arith.Moves
