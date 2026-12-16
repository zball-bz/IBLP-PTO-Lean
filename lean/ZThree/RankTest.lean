import ZThree.RankCompare

/-! A complete table has a uniform check, even when the upper
ordinal is a free variable. The check enforces the presence of every
row, including rows whose set of successful instances is empty.
-/
namespace GapStudy.ThreeSort.Local.Obj.Clock
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G b g i x p y z k : Obj D} {φ : Query}
    {X : Type} {τ : Input D X} {u v d e : X → Obj D}

def Key (z k : Obj D) :=
  ∃ b, before b k ∧ (mem b z ∨ b=z) ∧ ∃ i, before i k ∧ Here i ∧ k=pair b i

theorem key_iff : Key z k ↔ mem k (Clock z) := by
  constructor
  · rintro ⟨_,_,m,_,_,l,rfl⟩
    exact mem_clock.mpr ⟨m,l⟩
  intro h
  obtain ⟨b,i,_,_,rfl⟩ := (mem_product _ _ _).mp h
  obtain ⟨m,l⟩ := mem_clock.mp h
  exact ⟨_,(before_pair _ _).1,m,_,(before_pair _ _).2,l,rfl⟩

theorem key_plain (n : Numerical W) (a : Mark W τ u) (b : Mark W τ v) :
    Plain W τ (fun w => Key (u w) (v w)) := by
  refine Plain.existsPart true b ?_
  intro Y υ π m y h
  have t := m.pull a
  refine ((Plain.mem h t).or (Plain.eq h t)).and (Plain.existsPart true (m.pull b) ?_)
  intro Z κ ρ l i k
  exact (Plain.mem k (Mark.const n.omega)).and
    (Plain.pair ((m.trans l).pull b) (l.pull h) k)

def Filled (g b : Obj D) :=
  ∀ i, Here i → ∃ k, before k g ∧ k=pair b i ∧ HasRow g k

theorem filled_test (n : Numerical W) (a : Mark W τ u) (b : Mark W τ v) :
    Plain W τ (fun w => Filled (u w) (v w)) := by
  refine Plain.forallPart false (Mark.const n.omega) ?_
  intro Y υ π m i h
  refine Plain.existsPart true (m.pull a) ?_
  intro Z κ ρ l k t
  let z := m.trans l
  exact (Plain.pair t (z.pull b) (l.pull h)).and (row_plain (z.pull a) t)

theorem filled_iff : Filled g b ↔ ∀ i, Here i → HasRow g (pair b i) := by
  refine ⟨?_,fun t i h => ?_⟩
  · intro a i m
    obtain ⟨_,_,rfl,k⟩ := a i m
    exact k
  obtain ⟨y,l,p⟩ := t _ h
  exact ⟨_,p.bounds.1,rfl,_,l,p⟩

theorem total_iff :
    (Filled g z ∧ ∀ b, mem b z → Filled g b) ↔ ∀ k, mem k (Clock z) → HasRow g k := by
  constructor
  · intro h k t
    obtain ⟨b,_,l,i,_,p,rfl⟩ := key_iff.mpr t
    exact filled_iff.mp (l.elim (h.2 _) (fun e => e.symm ▸ h.1)) _ p
  exact fun t => ⟨filled_iff.mpr fun _ a => t _ (mem_clock.mpr ⟨.inr rfl,a⟩),
    fun _ m => filled_iff.mpr fun _ a => t _ (mem_clock.mpr ⟨.inl m,a⟩)⟩

theorem check_iff :
    Table W K P G φ z g ↔ (Filled g z ∧ ∀ b, mem b z → Filled g b) ∧
      ∀ k, before k g → ∀ y, before y g → At g k y →
        Key z k ∧ Equation W K P G φ g k y := by
  rw [total_iff]
  refine ⟨?_,?_⟩
  · intro h
    exact ⟨h.2,fun _ _ _ _ m => ⟨key_iff.mpr (h.1.read m).1,(h.1.read m).2.2⟩⟩
  rintro ⟨t,k⟩
  exact ⟨fun _ m _ h d => ⟨key_iff.mp (k _ m _ h d).1,
    fun _ a _ => t _ a,(k _ m _ h d).2⟩,t⟩

theorem table_delta (H : Gauge W K P G) (φ : Query) (a : Mark W τ u) (q : Mark W τ v) :
    Delta W 1 τ (fun w => Table W K P G φ (u w) (v w)) := by
  have t : Plain W τ (fun w => Filled (v w) (u w) ∧ ∀ b, mem b (u w) → Filled (v w) b) := by
    refine (filled_test H.numbers q a).and (Plain.forallPart false a ?_)
    intro Y υ π m b k
    exact filled_test H.numbers (m.pull q) k
  have s := H.rules
  simp only [check_iff]
  refine (t.delta _).and s (Delta.allPart s true q ?_)
  intro Y υ π m k l
  refine Delta.allPart s true (m.pull q) ?_
  intro Z κ ρ n y f
  let e := m.trans n
  have h := e.pull q
  have v := n.pull l
  exact ((Plain.entry h v f).delta _).imp s
    (((key_plain H.numbers (e.pull a) v).delta _).and s (equation_test H φ h v f))

#print axioms table_delta
end GapStudy.ThreeSort.Local.Obj.Clock
