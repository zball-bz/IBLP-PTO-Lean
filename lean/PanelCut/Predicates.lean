import PanelCut.Back

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section
theorem Field_iff {A : World} {k s t i : A.N} : Field A k s t i ↔
    (Icon A s t i (φ A k i)) ∧
    (0 < i → Leg A k s t i) ∧
    (i<P A k → hot A s i → Rejoin A k s t i) ∧
    (i=P A k → q A t (φ A k i)=φ A k (q A s i)) ∧
    (P A k < i → q A t (φ A k i)=φ A k (q A s i)+width A k s t (q A s i)) ∧
    (P A k ≤ i → hot A s i → RunHot A k s t i) ∧
    (P A k ≤ i → ¬hot A s i → ¬hot A t (φ A k i)) := by
  constructor
  · intro t;exact ⟨t.icon,t.leg,t.small,t.root,t.high,t.pass,t.idle⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6⟩

theorem Field_def {Γ : Context} {k s t i : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ i) :
    Def Γ (fun A w => Field A (k A w) (s A w) (t A w) (i A w)) := by
  simp only [Field_iff]
  route_form

theorem Endpoint_iff {A : World} {t i n o h r : A.N} : Endpoint A t i n o h r ↔
    (on A t i) ∧
    (slot A t i=n) ∧
    (start A t i ↔ o≠0) ∧
    (hot A t i ↔ h≠0) ∧
    (h≠0 → rho A t i=r) := by
  constructor
  · intro t;exact ⟨t.marked,t.slot,t.start,t.hot,t.rho⟩
  rintro ⟨v0,v1,v2,v3,v4⟩
  exact ⟨v0,v1,v2,v3,v4⟩

theorem Endpoint_def {Γ : Context} {t i n o h r : Value Γ} (h0 : Term Γ t) (h1 : Term Γ i) (h2 : Term Γ n) (h3 : Term Γ o) (h4 : Term Γ h) (h5 : Term Γ r) :
    Def Γ (fun A w => Endpoint A (t A w) (i A w) (n A w) (o A w) (h A w) (r A w)) := by
  simp only [Endpoint_iff]
  route_form

theorem Edited_iff {A : World} {s i n o h r t : A.N} : Edited A s i n o h r t ↔
    (Normalize A t) ∧
    (raw A t=raw A s) ∧
    (tip A t=i) ∧
    (∀ j, j < i → Identical A s t j) ∧
    (∀ j, i<j → ¬on A t j) ∧
    (Endpoint A t i n o h r) := by
  constructor
  · intro t;exact ⟨t.canon,t.rows,t.tip,t.early,t.more,t.endAt⟩
  rintro ⟨v0,v1,v2,v3,v4,v5⟩
  exact ⟨v0,v1,v2,v3,v4,v5⟩

theorem Edited_def {Γ : Context} {s i n o h r t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ i) (h2 : Term Γ n) (h3 : Term Γ o) (h4 : Term Γ h) (h5 : Term Γ r) (h6 : Term Γ t) :
    Def Γ (fun A w => Edited A (s A w) (i A w) (n A w) (o A w) (h A w) (r A w) (t A w)) := by
  simp only [Edited_iff]
  route_form

theorem Continues_iff {A : World} {k s t u v n : A.N} : Continues A k s t u v n ↔
    (Reply A s k t) ∧
    (P A k≤n) ∧
    (Agrees A s u n) ∧
    (Agrees A t v (φ A k n)) ∧
    (Stem A v) := by
  constructor
  · intro t;exact ⟨t.old,t.cut,t.left,t.right,t.stem⟩
  rintro ⟨v0,v1,v2,v3,v4⟩
  exact ⟨v0,v1,v2,v3,v4⟩

theorem Continues_def {Γ : Context} {k s t u v n : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ u) (h4 : Term Γ v) (h5 : Term Γ n) :
    Def Γ (fun A w => Continues A (k A w) (s A w) (t A w) (u A w) (v A w) (n A w)) := by
  simp only [Continues_iff]
  route_form

theorem Projected_iff {A : World} {k u t w v : A.N} : Projected A k u t w v ↔
    (Step A u k w v) ∧
    (Prune A t v) ∧
    (Blue A u k v) ∧
    (tip A v=φ A k (tip A u)+width A k u t (tip A u)) := by
  constructor
  · intro t;exact ⟨t.step,t.smaller,t.blue,t.endAt⟩
  rintro ⟨v0,v1,v2,v3⟩
  exact ⟨v0,v1,v2,v3⟩

theorem Projected_def {Γ : Context} {k u t w v : Value Γ} (h0 : Term Γ k) (h1 : Term Γ u) (h2 : Term Γ t) (h3 : Term Γ w) (h4 : Term Γ v) :
    Def Γ (fun A ctx => Projected A (k A ctx) (u A ctx) (t A ctx) (w A ctx) (v A ctx)) := by
  simp only [Projected_iff]
  route_form

theorem Portion_iff {A : World} {k s t u v : A.N} : Portion A k s t u v ↔
    (Prune A s u) ∧
    (Reply A s k t) ∧
    (P A k≤tip A u) ∧
    (hot A u (tip A u)) ∧
    (Prune A t v) ∧
    (tip A v=φ A k (tip A u)+width A k u t (tip A u)) ∧
    (slot A v (tip A v)=slot A t (tip A v)) ∧
    (start A v (tip A v) ↔ start A t (tip A v)) ∧
    (hot A v (tip A v)) ∧
    (rho A v (tip A v)=φ A k (rho A u (tip A u))) := by
  constructor
  · intro t;exact ⟨t.source,t.old,t.cut,t.active,t.part,t.endAt,t.endSlot,t.endStart,t.link,t.origin⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩

theorem Portion_def {Γ : Context} {k s t u v : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ u) (h4 : Term Γ v) :
    Def Γ (fun A w => Portion A (k A w) (s A w) (t A w) (u A w) (v A w)) := by
  simp only [Portion_iff]
  route_form

#print axioms Portion_def
#print axioms Projected_def
end
end GapStudy.ThreeSort.Local.Arith.Moves
