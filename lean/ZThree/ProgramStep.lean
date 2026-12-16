import ZThree.HighSequence

/-! Numerical program equations in the working universe. Input
combination uses exactly the pairing operation of the underlying
Raw structure. Intermediate values remain bounded by omega. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space OneY.PairPTO.ACA
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {X : Type} {τ : Input D X} {x y z v : X → Obj D}
    {R S : Obj D → Obj D → Prop} {c d : Nat.Partrec.Code}

theorem Numerical.up {V : Scope D} (n : Numerical W) (u : Within W V) : Numerical V :=
  ⟨u n.omega,u n.finite⟩

theorem plain_pack (n : Numerical W) (x' : Mark W τ x) (y' : Mark W τ y) (z' : Mark W τ z) :
    Plain W τ (fun w => pack (x w) (y w) (z w)) :=
  fun {_} u {_ _ _} m =>
    pack_def (n.up u) (m.pull (x'.widen u)) (m.pull (y'.widen u)) (m.pull (z'.widen u))

namespace ProgramRead
structure Reads (W : Scope D) (c : Nat.Partrec.Code) (R : Obj D → Obj D → Prop) : Prop where
  low : LocalRelation W R
  eval : ∀ i j, R (natObj D i) (natObj D j) ↔ D.B.ar.raw.run c i j

def Inputs (R : Obj D → Obj D → Prop) (a b y : Obj D) :=
  ∃ u, Here u ∧ pack a b u ∧ R u y

def Recur (S : Obj D → Obj D → Prop) (a i v y : Obj D) :=
  ∃ u, Here u ∧ pack i v u ∧ Inputs S a u y

theorem input_test (n : Numerical W) (h : LocalRelation W R)
    (a : Mark W τ x) (b : Mark W τ y) (t : Mark W τ z) :
    Plain W τ (fun w => Inputs R (x w) (y w) (z w)) := by
  refine Plain.existsPart false (Mark.const n.omega) ?_
  intro Y υ π m u k
  exact (plain_pack n (m.pull a) (m.pull b) k).and (h k (m.pull t))

theorem recur_test (n : Numerical W) (h : LocalRelation W S) (a : Mark W τ x)
    (b : Mark W τ y) (p : Mark W τ v) (t : Mark W τ z) :
    Plain W τ (fun w => Recur S (x w) (y w) (v w) (z w)) := by
  refine Plain.existsPart false (Mark.const n.omega) ?_
  intro Y υ π m u k
  exact (plain_pack n (m.pull b) (m.pull p) k).and
    (input_test n h (m.pull a) k (m.pull t))

theorem Reads.input (h : Reads W c R) (i j k : M.N) :
    Inputs R (natObj D i) (natObj D j) (natObj D k) ↔
      D.B.ar.raw.run c (D.B.pack i j) k := by
  constructor
  · rintro ⟨u,m,l,t⟩
    obtain ⟨x,rfl⟩ := (numbers _).mp m
    obtain rfl := (pack_eq _ _ _ _).mp l
    exact (h.eval _ _).mp t
  exact fun p => ⟨_,nat_mem _ _,(pack_eq _ _ _ _).mpr rfl,(h.eval _ _).mpr p⟩

theorem Reads.recur (h : Reads W c R) (i j k l : M.N) :
    Recur R (natObj D i) (natObj D j) (natObj D k) (natObj D l) ↔
      D.B.ar.raw.run c (D.B.pack i (D.B.pack j k)) l := by
  constructor
  · rintro ⟨u,m,p,t⟩
    obtain ⟨x,rfl⟩ := (numbers _).mp m
    obtain rfl := (pack_eq _ _ _ _).mp p
    exact (h.input _ _ _).mp t
  exact fun p => ⟨_,nat_mem _ _,(pack_eq _ _ _ _).mpr rfl,(h.input _ _ _).mpr p⟩

end ProgramRead
#print axioms ProgramRead.Reads.recur
end GapStudy.ThreeSort.Local.Obj
