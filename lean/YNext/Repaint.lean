import YNext.ExactLimit

/-! Reconstruct the original node graphs after relabelling. Only
the finite endpoint comparisons below need to be checked. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n m : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}
open IBLP IBLP.WF030.Board IBLP.WF030.Block
variable {s t u : Board} {k₀ : Block} {g h : Graph}

variable {L K : ℕ→Tag r}

def nodeAt (s : Board) (K : ℕ→Tag r) (i : ℕ) : Node :=
  ⟨(K i).pt,s.slot i,s.start i,
    (s.node i).out.map (fun p =>
      (p.1,graphOf (K (s.e i)).pt (Tag.rise (K (s.e i)).owner (K i).owner)))⟩

def repaint (s : Board) (K : ℕ→Tag r) : Board := make s.raw s.tip s.on (nodeAt s K) s.bounded

namespace Paint
theorem read (v : s.on i) : (repaint s K).node i=nodeAt s K i := by
  rw [repaint,make];exact if_pos v

theorem write (v : s.on i) : (repaint s K).pos i=(K i).pt :=
  congrArg Node.pos (read v)

theorem strip (s : Board) (K : ℕ→Tag r) (i : ℕ) :
    (nodeAt s K i).slot=s.slot i ∧ (nodeAt s K i).start=s.start i ∧
    ((nodeAt s K i).hot ↔ s.hot i) ∧ (nodeAt s K i).rho=s.rho i := by
  refine ⟨rfl,rfl,?_,?_⟩ <;>
    simp only [nodeAt,Board.hot,Board.rho,Node.hot,Node.rho] <;>
    cases (s.node i).out <;> simp

theorem all (s : Board) (K : ℕ→Tag r) (i : ℕ) :
    (repaint s K).slot i=s.slot i ∧ (repaint s K).start i=s.start i ∧
    ((repaint s K).hot i ↔ s.hot i) ∧ (repaint s K).rho i=s.rho i := by
  by_cases h : s.on i
  · change ((repaint s K).node i).slot=_ ∧ ((repaint s K).node i).start=_ ∧
      (((repaint s K).node i).hot ↔ _) ∧ ((repaint s K).node i).rho=_
    rw [read h];exact strip _ _ _
  unfold Board.slot Board.start Board.hot Board.rho
  have g : (repaint s K).node i=nodeAt s K 0 := by rw [repaint,make];exact if_neg h
  rw [g,s.off h]
  exact strip _ _ _

theorem form (s : Board) (K : ℕ→Tag r) : SameForm s (repaint s K) :=
  ⟨rfl,rfl,fun _ => Iff.rfl,fun i => (all _ _ i).1,fun i => iff_of_eq (all _ _ i).2.1,
    fun i => (all _ _ i).2.2.1,fun i => (all _ _ i).2.2.2⟩

theorem outgoing (K : ℕ→Tag r) (v : s.on i) (h : s.hot i) :
    (repaint s K).J i=graphOf (K (s.e i)).pt (Tag.rise (K (s.e i)).owner (K i).owner) := by
  rw [Board.J,read v,Node.J,nodeAt]
  rw [show (s.node i).out=_ from (s.node i).out_eq h];rfl
end Paint

structure Tones (s : Board) (K : ℕ→Tag r) : Prop where
  real : ∀ i, s.on i → (K i).real=true
  red : ∀ i j, s.edge i j → s.slot j=0 → (K i).Before (K j)
  blue : ∀ i j, s.edge i j → s.slot j≠0 → K i=K j
  jump : ∀ i, s.on i → s.hot i → (K (s.e i)).owner.Before (K i).owner
  relay : ∀ i, s.on i → s.hot i →
    Tag.send (K (s.e i)).owner (K i).owner (K (s.p i))=K i
  exit : ∀ i j, s.edge i j → s.hot i →
    let a := K (s.e i)
    Tag.send a.owner (K i).owner a=K j ∨ (Tag.send a.owner (K i).owner a).Before (K j)

theorem Written.tones (w : Written s K) : Tones s K := by
  refine ⟨w.real,fun i j a => w.red a.left a.right a.lt,?_,
    w.jump,fun i a => w.data a,fun i j a => w.next a⟩
  intro i j a b
  have e := ((w.live.follow a).resolve_left (fun x => b x.2)).1
  apply Tag.unique
  rw [←w.at_pos _ a.left,←w.at_pos _ a.right]
  exact e

#print axioms Paint.form
end
end YNext.Rates
