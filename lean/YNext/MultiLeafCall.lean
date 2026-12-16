import YNext.MultiLeafPoint

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)
variable {A C : Key B} {b : Fin (m+1)} {d₀ : ℕ}

open Arith.Moves.Siblings


variable {s₁ : B.O}

/-! A genuine whole-block supplier at the next leaf. The left
part through i is the only prescribed part of the new address list.
The previous occurrence of the lowered price itself need not be low. -/

theorem leaf_call (z : Game T R) (x : Locked T R δ) (lo : Available (rise δ).rev m s)
    (u : stamp m s i=atTop b A 0) (y : Lowers δ A C) (p : Dropped m s s₁ i)
    (y₀ : stamp m s₁ i=atTop b C 0)
    (v : Plant (d₀+1) B.A (sheet s₁) i)
    (t : sheet d=cluster d₀ B.A (sheet s₁) i) (l : Added s₁ d (atTop b A 0)) :
    Provided T R d (control d₀ B.A (sheet s₁) i) := by
  intro j f h a g
  let r := control d₀ B.A (sheet s₁) i
  let K := block B.A (sheet d) r j
  have c := control_low d₀ B.A (sheet s₁) i
  have s₀ := p.lawful.stem
  have old := l.step.keep s₀ v.1.edge
  have low : base B.A K=i := (blockBase c.1 _ _).trans c.2.2.1
  have cut : P B.A K=tip B.A (sheet s₁) := (blockP c.1 _ _).trans c.2.1
  have ext (j) (n : listed s j) : listed d j :=
    l.step.inOld s₀ (by rw [p.same];exact n)
  obtain ⟨w,b₀,n,e⟩ := leaf_pivot v t l p.last.cont j h g
  have fixed : CarriesTo m s i K f := by
    intro q o b
    rcases b.eq_or_lt with rfl|b
    · rw [←e,n,u]
    have o₁ : listed s₁ q := by rw [listed,p.same];exact o
    rw [g.old (i:=q) (b.trans_eq low.symm),h.fixed c.1 (ext q o) (b.trans_eq c.2.2.1.symm),
      l.keep _ o₁,p.keep _ o b]
  have q (j) (o : listed s j) (b : j< i) : listed f (φ B.A K j) ∧ φ B.A K j<φ B.A K i :=
    ⟨(w.low.point _ (ext j o) ((b.trans old.lt).trans_eq cut.symm)).marked,
      g.strict (ext j o) old.left b⟩
  obtain ⟨g₀,w₀,h₀,a₀,b₁⟩ := x.solo z lo y p.pair.adj.left u b₀ a e fixed q
  refine ⟨g₀,z.call ⟨g,by rw [w₀];exact w,?_⟩ l.legal h₀⟩
  intro j' h' b'
  have pr := l.legal.stem.tight _ _ _ old h' (b'.trans_eq cut)
  rcases pr.eq_or_lt with rfl|b₀
  · rw [a₀,l.keep _ v.1.edge.left,y₀]
  have o : listed s₁ j' :=
    (l.step.early.before _ (b₀.trans (s₀.below v.1.edge.left))).on.mpr h'
  have o₁ : listed s j' := by rw [listed,←p.same];exact o
  rw [b₁ j' o₁ b₀,l.keep _ o,p.keep _ o₁ b₀]

#print axioms leaf_call
end
end YNext.Inside.Language.Multi
