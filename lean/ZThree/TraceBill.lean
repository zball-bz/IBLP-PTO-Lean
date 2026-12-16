import ZThree.TopNames

/-! The entire predicate for a bad trace under a condition is a
ground name. Its negation does not need a global choice of replies
or a global collection of traces at all heights. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G b i d t p : Obj D} {φ : Query} {H : Gauge W K P G}
    {C : Spec H}

abbrev GateName (C : Spec H) (φ : Query) (i : Obj D) :=
  OpenName H (OneArg D) (fun v b d => C.legal v φ b i d)
abbrev ErrorName (C : Spec H) (φ : Query) (i : Obj D) :=
  OpenName H (extra (OneArg D)) (fun v b z => C.fault v φ b i z.1 z.2)
abbrev RequestName (C : Spec H) (φ : Query) (i : Obj D) :=
  OpenName H (extra (OneArg D)) (fun v b z => C.request v φ b i z.1 z.2)

def Bad (B : ErrorName C φ i) (b d p : Obj D) :=
  ∃ t, before t b ∧ B.value (d,t) p ∧ Charged W K P G φ b i t p

theorem bad_keeps (B : ErrorName C φ i) (u : W.has b) (a : W.has d) :
    Persistent P (Bad B b d) := by
  rintro q m ⟨t,l,k,c⟩ p h
  have e := B.regular _ ((Active.one a).extra (Scope.lower u l))
  exact ⟨t,l,e.keep q m k _ h,(charged_regular H φ u i t).keep q m c _ h⟩

theorem bad_slice (B : ErrorName C φ i) (u : W.has b) (a : W.has d) (j : Here i) :
    Slice W P (Bad B b d) := by
  refine H.rules.sep (b:=false) (H.rules.existsPart true (Mark.const u) ?_) H.force.has
  intro X τ π m t k
  have p := m.pull (Mark.id _)
  exact H.rules.both (B.double (Mark.const a) k p false)
    (charged_cost H φ u (Scope.down H.numbers.omega j) k p false)

theorem bad_read (v : Generic W K P) (B : ErrorName C φ i)
    (u : W.has (ordinal A)) (e : FixedPos W K (ordinal A)) (a : before d (ordinal A))
    (j : Here i) :
    v.TrueAt (Bad B (ordinal A) d) ↔ ∃ t, before t (ordinal A) ∧
      C.fault v φ (ordinal A) i d t ∧ Defends v G φ (ordinal A) i t := by
  have m := WithinSet.one ((level_order _ _).mpr a)
  refine v.witness.trans (exists_congr fun t => and_congr_right fun h => ?_)
  have l := m.bind ((level_order _ _).mpr h)
  exact (v.conj (B.regular _ (l.active (Scope.lower_level u))).keep
    (charged_regular H φ u i t).keep).trans
      (and_congr (B.read u e _ l v)
        (charged v H φ u (Scope.down H.numbers.omega j) (Scope.lower u h)))

theorem high_row [_root_.Countable M.R] [_root_.Countable M.F]
    (s : Engine.Implements G φ C.row) (L : GateName C φ i) (B : ErrorName C φ i)
    (u : W.has (ordinal A)) (e : FixedPos W K (ordinal A)) (a : before d (ordinal A))
    (j : Here i) (m : mem p P) :
    Gamma W K P G φ (ordinal A) i d p ↔
      L.value d p ∧ Deny P (Bad B (ordinal A) d) p := by
  have h := Scope.lower u a
  have f := L.regular _ (.one h)
  have g := Deny.regular (bad_keeps B u h)
  refine H.force.identify m (gamma_regular H φ u _ _) (f.conj g) ?_
  intro v
  have t := s v u (v.pos_fixed e) j a
  exact t.trans ((v.conj f.keep g.keep).trans (and_congr
    (L.read u e d (.one ((level_order _ _).mpr a)) v)
    ((v.denied (bad_slice B u h j) (bad_keeps B u h)).trans
      (not_congr (bad_read v B u e a j))))).symm

#print axioms high_row
end GapStudy.ThreeSort.Local.Obj.Lab
