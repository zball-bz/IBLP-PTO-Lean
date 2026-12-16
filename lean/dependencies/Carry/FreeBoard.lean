/-
Numerical board interface adapted from OneYTruth/BareGap/Tokens.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be,
Apache-2.0, see ../LICENSE-WO-PTO-Lean. The edge predicate now
accepts every threshold below the visible value. There is no
root-ancestry test. Each public price has a separate static index.
-/
import Carry.TopicPR
import Carry.SameWidth
import OneYTruth.BareGap.Tokens

namespace OneY.PairPTO.Window.Relax.Serial
open Scripts (Cmd Box pack read read_pack cutB)
open Encodable ACA.Geo ACA.Geo.Mixed
open ACA.Geo.Mixed.Standard (unpack num unpack_num)
variable {d m n i p x y a k c u h l z t : ℕ} {D : Scores}

def level (d i p : ℕ) := if i<d then i else d+p

def addr (d i p : ℕ) := if i<d then p else 0

def price {d m : ℕ} (i : Fin (d+m)) (a : ℕ) := if i.val<d then a else i.val-d

def claim (d m : ℕ) (i : Fin (d+m)) (A : Box) (a x y : ℕ) :=
  let k := min i.val d
  let p := price i a
  a≤x ∧ x<y ∧ y<A.1 ∧ p≤x ∧ a=addr d k p ∧ p<(read A).2 k x y

def trace (d m : ℕ) (p : List ℕ) (q : List Cmd) :=
  runB (d+1) q (Sort.run (d+1) m p)

def mark (d m z : ℕ) := ∃ p q, trace d m p q = some (unpack z)

def work (d z t h : ℕ) := ∃ q : List Cmd, ∃ l, q.length = h ∧
  cutB (d+1) l (runB (d+1) q (some (unpack z))) = some (unpack t)

def board (d m : ℕ) : Board ℕ (d+m) where
  width z := (unpack z).1
  mark := mark d m
  edge z i := claim d m i (unpack z)
  work := work d

@[simp] theorem width (d m n : ℕ) (D : Scores) :
    (board d m).width (num d n D)=n := by simp only [board,unpack_num];rfl

theorem shape (d m z : ℕ) : (board d m).Shape z := by
  intro _ _ _ _ e
  exact ⟨e.1,e.2.1,e.2.2.1⟩

theorem to_edge {w : Fin (d+m)} (hi : i≤d) (px : p≤x) (xy : x<y) (yn : y<n)
    (e : p<D i x y) (hw : level d i p=w.val) :
    (board d m).edge (num d n D) w (addr d i p) x y := by
  have s : min w.val d=i := by rw [←hw];unfold level;split <;> omega
  have a : price w (addr d i p)=p := by
    unfold price addr;rw [←hw];unfold level;split_ifs <;> omega
  simp only [board,claim,unpack_num,s,a,read_pack (Nat.lt_succ_of_le hi) xy.le yn]
  exact ⟨by unfold addr;split <;> omega,xy,yn,px,trivial,e⟩

theorem of_edge {w : Fin (d+m)} (h : (board d m).edge (num d n D) w a x y) :
    ∃ i p, i≤d ∧ p≤x ∧ x<y ∧ y<n ∧ p<D i x y ∧ level d i p=w.val ∧ a=addr d i p := by
  let i := min w.val d
  have hi : min w.val d≤d := min_le_right ..
  have s := shape _ _ _ _ _ _ _ h
  have e : y<n := s.2.2.trans_eq (width ..)
  simp only [board,claim,unpack_num,read_pack (Nat.lt_succ_of_le hi) s.2.1.le e] at h
  refine ⟨_,_,hi,h.2.2.2.1,s.2.1,e,h.2.2.2.2.2,?_,h.2.2.2.2.1⟩
  unfold level price;split_ifs <;> omega

structure Clean (d m n : ℕ) (D : Scores) : Prop where
  good : Neighbour.Good d n D
  strict : ∀ {x y}, x<y → y<n → D d x y≤m
  diag : ∀ x, x<n → D d x x≤m+1

theorem Clean.init (d m : ℕ) : Clean d m m Scores.initial :=
  ⟨Neighbour.good ..,fun q h => q.trans h,fun _ h => Nat.le_succ_of_le h⟩

theorem Clean.prepare {e} {F : Scores} (w : Clean d m n D) (t : Prep d n D l F e) :
    Clean d m l F := by
  induction t with
  | refl => exact w
  | step j a b k p ih =>
    have h := top_bound ih.strict ih.diag a b k p
    exact ⟨ih.good.next a b (Nat.le_of_lt_succ k) p,h.1,h.2⟩

theorem Clean.round {F : Scores} (w : Clean d m n D) (h : step d (l,F) (n,D)) :
    Clean d m l F := by
  obtain ⟨b,V,g,t,p,rfl⟩ := h
  have a := w.prepare t
  exact ⟨a.good.trim p.le,fun v z => a.strict v (z.trans p),
    fun _ v => a.diag _ (v.trans p)⟩

#print axioms of_edge
#print axioms Clean.round
end OneY.PairPTO.Window.Relax.Serial
