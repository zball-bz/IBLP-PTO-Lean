import YNext.MultiStair
import YNext.GameTranscribe

namespace YNext.Inside.LongTiles
open GapStudy GapStudy.ThreeSort.Local GapStudy.ThreeSort.Local.Arith
open GapStudy.ThreeSort.Local.Arith.Moves
open IBLP IBLP.Shift Encodable Tiles Tiles.Mode
open scoped Classical Arith.Moves
noncomputable section
variable {X Y : Diagram} {a b d t : ℕ} {L : List ℕ}

/-! The first wide block is already F_d. Further blocks keep the
same pair of visible endpoints, bypassing every previous sibling. -/

def landing (X : Diagram) (a b : ℕ) (L : List ℕ) :=
  X++family b (WF030.quad 0 1 a b) L

def portion (X : Diagram) (a b d : ℕ) (L : List ℕ) :=
  X++(wide d).done a b L

theorem split (X : Diagram) (a b d : ℕ) (L : List ℕ) :
    portion X a b d L=landing X a b L++(wide d).more a b (b+1+L.length) := by
  rw [portion,Mode.done,←List.append_assoc]
  rfl

theorem landing_prefix (X : Diagram) (a b d : ℕ) (L : List ℕ) :
    landing X a b L <+: portion X a b d L :=
  ⟨_,(split X a b d L).symm⟩

theorem landing_length (h : X.length+1=b) :
    (landing X a b L).length+1=b+1+L.length := by
  rw [landing,List.length_append,fam_len];omega

theorem portion_length (h : X.length+1=b) :
    (portion X a b d L).length+1=b+(wide d).width+L.length := by
  rw [portion,List.length_append,Mode.done_len];omega

theorem start (d t : ℕ) : root2++(wide d).fitted 2 3 [] (t+1)=expand (F (d+1)) t := by
  rw [Mode.fitted,←List.append_assoc,F_expand]
  have e : root2++(wide d).done 2 3 []=F d := by
    rw [Mode.done,Mode.more,show (3+1+([] : List ℕ).length)=4 from rfl,twigs_eq]
    rfl
  rw [e]
  congr 2
  change 3+(d+2)+0=5+d;omega

theorem proper_F (d : ℕ) : proper (F d) := by
  have p : proper (op D 1) := ⟨1,Path.here _⟩
  have g : proper J := J_eq ▸ (p.step 1).step 1
  have q := g.step (d+2)
  rw [J_full] at q
  have a : F d <+: F (d+1) := by rw [F_succ];exact List.prefix_append _ _
  have b : F (d+1) <+: F (d+2) := by rw [F_succ (d+1)];exact List.prefix_append _ _
  exact q.prefix (a.trans b)

theorem positive (d : ℕ) : 0<(IBLP.active (F (d+1))).pivot := by
  rw [F_succ,IBLP.WF030.lastLine]
  exact Nat.zero_lt_succ 2

theorem formula (d h : ℕ) : root2++(wide d).fitted 2 3 [] (h+2)=op (F (d+1)) (h+2) := by
  rw [start,expand_op (positive d)]

#print axioms formula
#print axioms proper_F
end
end YNext.Inside.LongTiles
