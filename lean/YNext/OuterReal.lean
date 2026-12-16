import YNext.Interior

/-! Transfer the old positive part to arbitrary outer arithmetic sets.
The external counterexample need not have been present in the old
universe. Its image under an old rank graph is obtained by one
bounded separation, then excluded by outer regularity. -/
namespace YNext.Inside
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Formula Function Levels Check Bare
open GapStudy GapStudy.History GapStudy.ThreeSort.Local
open IBLP
open scoped Classical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {P : Presentation}
variable {X : Diagram}

variable {B : Case n}

namespace Case.Table
open BoundedDef
variable (T : Table B)


theorem image (f b : B.O) {P : B.N→Prop} (p : B.Real P) :
    ∃ a : B.U, (∀ z, Mem B.V z a → Mem B.V z b.val) ∧
       ∀ v : B.O, Mem B.rel v b →
        (Mem B.V v.val a ↔ ∃ i, P i ∧ T.good i ∧ Graph.Entry B.rel f (B.number i) v) := by
  obtain ⟨D,_,rfl⟩ := p
  let Y := {u : B.O // Mem B.rel u b}
  let F := fun x : Y => x.val.val
  have hf : Term {F} F := .inl rfl
  let c := fun i : B.N => i.val
  have e := Term.snd {F} c
  have q : Def B.V (up {F} c) (fun x =>
      Mem B.V x.2.val D ∧ Mem B.V x.2.val T.G.val ∧ Graph.Entry B.V f.val x.2.val (F x.1)) :=
    (Def.mem e (.const _)).and ((Def.mem e (.const _)).and
      (Def.entry (.const _) e (hf.fst c)))
  obtain ⟨a,z,h⟩ := (q.ex (BoundedDef.numbers B.H)).separate B.H b.val (fun x => x.property)
  refine ⟨_,z,fun v m => (h ⟨v,m⟩).trans (exists_congr fun i => ?_)⟩
  exact and_congr Iff.rfl (and_congr Iff.rfl (Image.entry_part B.H f (B.number i) v).symm)

theorem excludes {P : B.N→Prop} (p : B.Real P)
    (alive : ∀ i, P i → ∃ j, B.W stepIndex i j ∧ P j) (i : B.N) (g : T.good i) : ¬P i := by
  intro h
  obtain ⟨f,b,all,step⟩ := SetRank.collapse B.H.model T.well
  obtain ⟨a,down,im⟩ := T.image f b p
  obtain ⟨x,m,v⟩ := all _ g
  have nz := (im x m).mpr ⟨i,h,g,v⟩
  obtain ⟨y,u,stop⟩ := Canonical.regular B.H a ⟨_,nz⟩
  let yy : B.O := ⟨y,B.H.closed b.property (down _ u)⟩
  obtain ⟨j,hj,t,r⟩ := (im yy (down _ u)).mp u
  obtain ⟨k,e,z⟩ := alive j hj
  have q := (T.progresses j).mp t k e
  obtain ⟨w,o,l⟩ := all _ q
  exact stop w.val ((step _ _ r w).mpr ⟨_,q,(T.step _ _).mpr e,l⟩) ((im w o).mpr ⟨_,z,q,l⟩)

theorem valid (g : T.good (Arith.diagram B.A X)) : Valid B.W B.Real (terminateAx X) := by
  obtain ⟨A,a⟩ := B.truth.existsSet
  letI : Nonempty (Num B.V) := ⟨B.raw.zero⟩
  apply (valid_noLiveSet a _ _).mpr
  rintro ⟨Y,y,⟨x,i,u,h⟩,d⟩
  rw [Case.W,startSymbol,OmegaY.PTO.Sentence.graph_const B.raw] at u
  have e : Arith.diagram B.A X=i := u
  exact T.excludes y d _ g (e.symm ▸ h)

end Case.Table

theorem upper (s : WF030.Sound X) (hn : 0<n)
    (done : ∀ B : Case n, ∀ T : Case.Table B, T.good (Arith.diagram B.A X)) :
    Shift.R X<seedRank (n+1) := by
  apply bound s hn
  intro B
  obtain ⟨T⟩ := Case.table B
  exact T.valid (done B T)

#print axioms Case.Table.excludes
#print axioms upper
end
end YNext.Inside
