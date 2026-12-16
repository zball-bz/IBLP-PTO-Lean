import PanelA.Canonical

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Equality after cleaning is extensional on the marked fields. -/
open Encodable
variable {A : World} {x y s t u i : A.N}

theorem Identical.refl (A : World) (s i : A.N) : Identical A s s i :=
  ⟨Iff.rfl,fun _ => rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ _ => rfl⟩

theorem Identical.symm (a : Identical A s t i) : Identical A t s i :=
  ⟨a.on.symm,fun h => (a.slot (a.on.mpr h)).symm, fun h => (a.start (a.on.mpr h)).symm,
    fun h => (a.hot (a.on.mpr h)).symm,fun h r =>
      (a.rho (a.on.mpr h) ((a.hot (a.on.mpr h)).mpr r)).symm⟩

theorem Identical.trans (a : Identical A s t i) (b : Identical A t u i) : Identical A s u i :=
  ⟨a.on.trans b.on,fun h => (a.slot h).trans (b.slot (a.on.mp h)),
    fun h => (a.start h).trans (b.start (a.on.mp h)),
    fun h => (a.hot h).trans (b.hot (a.on.mp h)),
    fun h r => (a.rho h r).trans (b.rho (a.on.mp h) ((a.hot h).mp r))⟩

theorem Same.symm (a : Same A s t) : Same A t s :=
  ⟨a.raw.symm,a.tip.symm,fun i => (a.item i).symm⟩
theorem Same.trans (a : Same A s t) (b : Same A t u) : Same A s u :=
  ⟨a.raw.trans b.raw,a.tip.trans b.tip,fun i => (a.item i).trans (b.item i)⟩

namespace Basic
def readOn (x : ℕ) := x.unpair.1≠0
def readSlot (x : ℕ) := x.unpair.2.unpair.1
def reads (x : ℕ) := x.unpair.2.unpair.2.unpair.1≠0
def burns (x : ℕ) := x.unpair.2.unpair.2.unpair.2.unpair.1≠0
def target (x : ℕ) := x.unpair.2.unpair.2.unpair.2.unpair.2

theorem eq {x y : ℕ} (h : readOn x ↔ readOn y)
    (a : readOn x → readSlot x=readSlot y) (b : readOn x → (reads x ↔ reads y))
    (c : readOn x → (burns x ↔ burns y))
    (d : readOn x → burns x → target x=target y) : compact x=compact y := by
  by_cases p : readOn x
  · have q := h.mp p
    have z : x.unpair.2.unpair.1=y.unpair.2.unpair.1 := a p
    simp only [compact,if_neg (show x.unpair.1≠0 from p),if_neg (show y.unpair.1≠0 from q),z]
    have l := not_iff_not.mpr (b p)
    have v := not_iff_not.mpr (c p)
    simp only [reads,ne_eq,not_not] at l
    simp only [burns,ne_eq,not_not] at v
    simp only [←l,←v]
    by_cases k : x.unpair.2.unpair.2.unpair.2.unpair.1=0
    · rw [if_pos k,if_pos k]
    have t := d p k
    unfold target at t
    rw [if_neg k,if_neg k,t]
  have q : ¬ readOn y := mt h.mpr p
  simp only [readOn,ne_eq,not_not] at p q
  simp only [compact,p,q,if_true]

theorem correct (x : ℕ) :
    (readOn x ↔ readOn (compact x)) ∧ (readOn x →
      readSlot x=readSlot (compact x) ∧ (reads x ↔ reads (compact x)) ∧
      (burns x ↔ burns (compact x)) ∧ (burns x → target x=target (compact x))) := by
  unfold readOn readSlot reads burns target compact
  by_cases p : x.unpair.1=0
  · simp [p]
  by_cases h : x.unpair.2.unpair.2.unpair.1=0 <;>
    by_cases r : x.unpair.2.unpair.2.unpair.2.unpair.1=0 <;> simp [p,h,r]
end Basic

theorem same_word {s t i : ℕ} (h : Identical genuine s t i) :
    cleanAt s i=cleanAt t i := by
  rw [Identical_iff] at h
  unfold on slot start hot rho flags node at h
  unfold cleanAt
  generalize item genuine s i=x, item genuine t i=y at h ⊢
  simp only [↓left_std,↓right_std] at h
  exact Basic.eq (x:=x) (y:=y) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem clean_unique {s t : ℕ} (h : Same genuine s t) : clean s=clean t := by
  have v : cleanAt s=cleanAt t := funext fun i => same_word (h.item i)
  rw [clean,clean,h.raw,h.tip,v]

theorem Same.clean_eq (h : Same A s t) : normalizeBoard A s=normalizeBoard A t := by
  suffices c : ∀ s t, Same A s t → normalizeBoard A s=normalizeBoard A t from c _ _ h
  apply Arith.transfer (P:=fun A => ∀ s t, Same A s t → normalizeBoard A s=normalizeBoard A t)
  · route_form
  intro s t q
  rw [clean_std,clean_std];exact clean_unique q

theorem Normalize.ext (a : Normalize A s) (b : Normalize A t) (h : Same A s t) : s=t :=
  (show s=normalizeBoard A s from Eq.symm a).trans (h.clean_eq.trans b)

#print axioms Normalize.ext

end
end GapStudy.ThreeSort.Local.Arith.Moves

