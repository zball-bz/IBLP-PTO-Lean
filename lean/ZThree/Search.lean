import ZThree.LoopTruth

/-! Unbounded numerical search is bounded in the set language by
the object omega. We follow the Raw equation, which requires actual
nonzero evaluations at all earlier indices, including in a model
with partial subprograms. -/
namespace GapStudy.ThreeSort.Local.Obj.ProgramRead
open Function Space OneY.PairPTO.ACA
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {R : Obj D → Obj D → Prop} {c : Nat.Partrec.Code}

def Found (R : Obj D → Obj D → Prop) (a m y : Obj D) :=
  ¬mem y m ∧ Inputs R a y (natObj D D.B.zero) ∧ ∀ t, Here t →
    ¬mem t m → mem t y → ∃ v, Here v ∧ Inputs R a t v ∧ v≠natObj D D.B.zero

def Search (R : Obj D → Obj D → Prop) (x y : Obj D) :=
  ∃ a, Here a ∧ ∃ m, Here m ∧ pack a m x ∧ Found R a m y

theorem found_test (n : Numerical W) (h : LocalRelation W R)
    {X : Type} {τ : Input D X} {u v w : X → Obj D}
    (p : Mark W τ u) (q : Mark W τ v) (l : Mark W τ w) :
    Plain W τ (fun z => Found R (u z) (v z) (w z)) := by
  refine (Plain.mem l q).neg.and
    ((input_test n h p l (Mark.const n.zero)).and (Plain.forallPart false (Mark.const n.omega) ?_))
  intro Y υ π m t k
  refine (Plain.mem k (m.pull q)).neg.imp
    ((Plain.mem k (m.pull l)).imp (Plain.existsPart false (Mark.const n.omega) ?_))
  intro Z κ ρ s v d
  exact (input_test n h ((m.trans s).pull p) (s.pull k) d).and
    (Plain.eq d (Mark.const n.zero)).neg

theorem found_eval (h : Reads W c R) (a m y : M.N) :
    Found R (natObj D a) (natObj D m) (natObj D y) ↔
      D.B.ar.raw.run (.rfind' c) (D.B.pack a m) y := by
  let B := D.B.ar.raw
  rw [Found,nat_lt,h.input,Ground.pack,B.rfind_eq]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
  · intro q t u l
    obtain ⟨v,m,k,j⟩ := q _ (nat_mem _ t) (mt (nat_lt _ _ _).mp u) ((nat_lt _ _ _).mpr l)
    obtain ⟨x,rfl⟩ := (numbers _).mp m
    exact ⟨_,(h.input _ _ _).mp k,fun e => j (congrArg _ e)⟩
  intro q x n b e
  obtain ⟨t,rfl⟩ := (numbers _).mp n
  obtain ⟨v,l,k⟩ := q t (mt (nat_lt _ _ _).mpr b) ((nat_lt _ _ _).mp e)
  exact ⟨_,nat_mem _ v,(h.input _ _ _).mpr l,fun w => k (nat_inj D w)⟩

theorem search (n : Numerical W) (p : Reads W c R) : Reads W (.rfind' c) (Search R) := by
  constructor
  · intro X τ x y h k
    refine Plain.existsPart false (Mark.const n.omega) ?_
    intro Y υ π m a s
    refine Plain.existsPart false (Mark.const n.omega) ?_
    intro Z κ ρ l i t
    let w := m.trans l
    exact (plain_pack n (l.pull s) t (w.pull h)).and
      (found_test n p.low (l.pull s) t (w.pull k))
  intro x y
  constructor
  · rintro ⟨a,h,i,k,t,r⟩
    obtain ⟨a,rfl⟩ := (numbers _).mp h
    obtain ⟨i,rfl⟩ := (numbers _).mp k
    obtain rfl := (pack_eq _ _ _ _).mp t
    exact (found_eval p _ _ _).mp r
  intro h
  let B := D.B.ar.raw
  exact ⟨_,nat_mem _ (B.left x),_,nat_mem _ (B.right x),
    (pack_eq _ _ _ _).mpr (B.pair_unpair x),(found_eval p _ _ _).mpr
      (by rw [Ground.pack,B.pair_unpair];exact h)⟩

#print axioms search
end GapStudy.ThreeSort.Local.Obj.ProgramRead
