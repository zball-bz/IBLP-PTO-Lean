import Carry.OpenIssue
import Carry.FreeTrace

/-! All widths in one board. A block of m dummy anchors and the next threshold precede the active columns. -/
namespace OneY.PairPTO.Window.Relax.Serial.Wide
open ACA ACA.Geo ACA.Geo.Mixed Encodable
open ACA.Geo.Mixed.Standard (unpack num unpack_num)
open Scripts (Cmd Box Program read pack read_pack cut cutB cutB_pack legal primrec_read primrec_cutB)
variable {d m n z t l h c u i j k x y a p : ℕ} {D : Scores}


def lift (m x : ℕ) := m+1+x
def place (m d i p : ℕ) := if i<d then lift m p else p
def rootAt (m d i a : ℕ) := if i<d then a-(m+1) else a
def state (m z : ℕ) := Nat.pair m z

def edge (d m : ℕ) (w : Fin (d+1)) (B : Box) (a x y : ℕ) :=
  let i := w.val
  let p := rootAt m d i a
  m<x ∧ x<y ∧ y<lift m B.1 ∧ a≤x ∧ p≤x-(m+1) ∧
  a=place m d i p ∧ (i=d → p<m) ∧ p<(read B).2 i (x-(m+1)) (y-(m+1))

def advance (d z t : ℕ) :=
  z.unpair.1=t.unpair.1 ∧ Sort.step (d+1) z.unpair.2 t.unpair.2

def board (d : ℕ) : Board ℕ (d+1) where
  width z := lift z.unpair.1 (unpack z.unpair.2).1
  mark z := Serial.mark d z.unpair.1 z.unpair.2
  work z t h := z.unpair.1=t.unpair.1 ∧ Serial.work d z.unpair.2 t.unpair.2 h
  edge z w := edge d z.unpair.1 w (unpack z.unpair.2)

@[simp] theorem unpack_state (m z : ℕ) : (state m z).unpair=(m,z) := Nat.unpair_pair _ _
theorem unpacked (z : ℕ) : state z.unpair.1 z.unpair.2=z := Nat.pair_unpair _
theorem unfold_edge {w : Fin (d+1)} :
    (board d).edge (state m z) w a x y ↔ edge d m w (unpack z) a x y := by
  simp only [board,unpack_state]

@[simp] theorem width (m d n : ℕ) (D : Scores) :
    (board d).width (state m (num d n D))=lift m n := by simp only [board,unpack_state,unpack_num];rfl

@[simp] theorem marked (m d z : ℕ) :
    (board d).mark (state m z) ↔ (Serial.board d m).mark z := by
  simp only [board,Serial.board,unpack_state]

@[simp] theorem working (m d z t h : ℕ) :
    (board d).work (state m z) (state m t) h ↔ Serial.work d z t h := by simp [board]

theorem shape (d z : ℕ) : (board d).Shape z := by
  intro i a x y e
  exact ⟨e.2.2.2.1,e.2.1,e.2.2.1⟩

theorem pay {w : Fin (d+1)} (px : p≤x) (xy : x<y) (yn : y<n)
    (high : w.val=d → p<m) (h : p<D w.val x y) :
    (board d).edge (state m (num d n D)) w (place m d w.val p) (lift m x) (lift m y) := by
  have e : rootAt m d w.val (place m d w.val p)=p := by
    unfold rootAt place lift;split_ifs <;> omega
  have sub (x : ℕ) : lift m x-(m+1)=x := by unfold lift;omega
  rw [unfold_edge,unpack_num]
  simp only [edge,e,sub,read_pack w.isLt xy.le yn]
  change _ ∧ _ ∧ lift m y < lift m n ∧ _ ∧ _
  exact ⟨by unfold lift;omega,by unfold lift;omega,by unfold lift;omega,
    by unfold place lift;split <;> omega,px,trivial,high,h⟩

theorem at_edge {w : Fin (d+1)}
    (e : (board d).edge (state m (num d n D)) w a x y) :
    ∃ A B p, x=lift m A ∧ y=lift m B ∧ a=place m d w.val p ∧
      p≤A ∧ A<B ∧ B<n ∧ (w.val=d → p<m) ∧ p<D w.val A B := by
  rw [unfold_edge,unpack_num] at e
  obtain ⟨mx,xy,yn,_,pa,p,h,q⟩ := e
  change y<lift m n at yn
  have l := show x-(m+1) < y-(m+1) by omega
  have u := show y-(m+1)<n by unfold lift at yn;omega
  rw [read_pack w.isLt l.le u] at q
  exact ⟨_,_,_,by unfold lift;omega,by unfold lift;omega,p,pa,l,u,h,q⟩

theorem init (d m : ℕ) :
    (board d).Load m (state m ((Sort.machine (d+1)).start m)) := by
  change (board d).Load m (state m (num d m Scores.initial))
  refine ⟨(marked ..).2 (Serial.init d m).1,by rw [width]; unfold lift; omega,shape _ _,?_⟩
  intro i a x y e
  obtain ⟨p,q,v,rfl,rfl,rfl,_,_,_,l,_⟩ := at_edge e
  refine ⟨by unfold lift;omega,(shape _ _ i _ _ _ e).1,?_⟩
  rintro rfl
  simpa [place] using l rfl

#print axioms init
#print axioms at_edge
end OneY.PairPTO.Window.Relax.Serial.Wide
