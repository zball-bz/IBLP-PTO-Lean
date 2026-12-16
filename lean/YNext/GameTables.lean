import YNext.GameAddStair
import YNext.OneYLower

/-! Exact physical chain from the first two rows, with a uniform
step even for the first stair of empty interior. -/
namespace YNext.Inside.Tables
open GapStudy GapStudy.ThreeSort.Local GapStudy.ThreeSort.Local.Arith
open GapStudy.ThreeSort.Local.Arith.Moves
open IBLP IBLP.Shift Encodable
open scoped Classical Arith.Moves
noncomputable section
variable {X : Diagram} {i j u v : ℕ} {L : List ℕ}


def level : ℕ→Diagram
  | 0 => Tiles.root2
  | n+1 => Bands.X n

def betweenPts : ℕ→List ℕ
  | 0 => []
  | n+1 => Bands.T n

def landing (n : ℕ) :=
  level n++family ((level n).length+1) (WF030.quad 0 1 (level n).length ((level n).length+1))
    (betweenPts n)

theorem road (n : ℕ) : Road (level n) 1 (betweenPts n) (level n).length := by
  cases n with
  | zero => exact .last ⟨by decide,le_rfl,rfl⟩
  | succ n => exact Bands.road n

theorem next (n : ℕ) : level (n+1)=landing n++
    [WF030.three (level n).length ((level n).length+1) ((landing n).length+1)] := by
  cases n with
  | zero => rfl
  | succ n =>
    have t : Bands.a (n+1)=(Bands.floor n).length+1 := by
      rw [Bands.a,Bands.step,List.length_append];rfl
    rw [level,Bands.step,t];rfl

theorem proper_level (n : ℕ) : proper (level n) := by
  have p : proper IBLP.B := ⟨0,by rw [takeB];exact Path.here _⟩
  cases n with
  | zero => exact p.prefix ⟨IBLP.B.drop 2,rfl⟩
  | succ n =>
    cases n with
    | zero => exact p.prefix ⟨IBLP.B.drop 4,rfl⟩
    | succ n =>
      rw [level,Bands.X,←expand_op (by decide)]
      exact p.step _

theorem proper_landing (n : ℕ) : proper (landing n) :=
  (proper_level (n+1)).prefix ⟨_,(next n).symm⟩

theorem predecessor {s : ℕ} (a : Stem genuine s) (e : Qedge (History.diagram (raw genuine s)) i j)
    (q : «on» genuine s j) : (Ordinary.frame a).edge i j := by
  have b := a.parent _ q ((lt_std ..).mpr (Nat.zero_lt_of_lt e.lt))
  rw [q_std,e.father] at b
  exact (Ordinary.edge_frame _ _ _).mp b

theorem along {s : ℕ} (a : Stem genuine s)
    (t : Road (History.diagram (raw genuine s)) i L j) (q : «on» genuine s j) :
    (Ordinary.frame a).Arc i L j := by
  induction t with
  | last e => exact .single (predecessor a e q)
  | more _ e ih =>
    have z := predecessor a e q
    exact (ih z.left).snoc z

theorem full_stair (s n : ℕ) (v : Live genuine s)
    (e : raw genuine s=encode (level n)) (h : tip genuine s=Arith.size genuine (raw genuine s))
    (l : edge genuine s 0 1) :
    Stair genuine s 0 1 (betweenPts n).length (encode (landing n)) := by
  have a := v.1.stem
  have y : History.diagram (raw genuine s)=level n := by rw [e,History.diagram_encode]
  rw [size_std,y] at h
  have r : Road (History.diagram (raw genuine s)) 1 (betweenPts n) (tip genuine s) := by
    rw [y,h];exact road n
  have t := WF030.quad.stair ((Ordinary.edge_frame a ..).mp l) (along a r a.top)
  apply Ordinary.project v.2.2.canonical t
  · rw [History.diagram_encode,y,landing,familyAll]
    unfold WF030.deck WF030.packRows WF030.Board.nxt
    simp only [Ordinary.frame,y,h]
  rw [reach_lit];exact proper_landing n

#print axioms full_stair
end
end YNext.Inside.Tables
