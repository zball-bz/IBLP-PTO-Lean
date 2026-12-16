import YNext.NoFill
import OneYTruth.PairPTO.Exact

/-! An upper certificate in Phyrion1343's *one-layer* score relation.
The additional demands from interface chains will be called bridges,
following the 01 upper bound of hzyhhzy. The score table itself is not
a BMS program, and the next payment will require no endpoint search. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open OneY.PairPTO (Score Scores)
variable {F G : Score} {side : Bool}

/-- A directed demand at a nonfinal row i. The witnessing interface
may occur either before or after i, on either side of its own cut. -/
def Bridge (X : Diagram) (r : Line) (i : ℕ) (s : Line) (side : Bool) (t : ℕ) :=
  0<dim r ∧ dim r<t ∧ t≤dim s ∧ r.pivot=pn s side (dim r) ∧
  pn s side t< i ∧ Under X (pn s side t) i

structure Cover (X : Diagram) (F : Score) : Prop where
  valid : F.Valid (X.length+1)
  cut : ∀ {i}, Site X i → dim (line X i)<F (line X i).pivot i
  ends : ∀ {i t}, Site X i → t<dim (line X i) → t<F ((line X i).dst t) i
  bridge : ∀ {i j side t}, Site X i → i<X.length → Site X j →
    Bridge X (line X i) i (line X j) side t → dim (line X i) < F (pn (line X j) side t) i

def update (X : Diagram) (F : Score) :=
  F.copy (active X).pivot X.length 0 (dim (active X)) 0

def view (D : Scores) (b : ℕ) : Score := fun x y => D 0 (b+x) (b+y)

theorem dim_small (s : Shape r i) : dim r < i := by
  have h (k) (l : k < r.pts.length) : k≤r.atN k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (s.strictly (by omega) l))
  exact (h (dim r) (by unfold dim;have := s.within;omega)).trans_lt s.pivotLt

theorem Cover.initial (X : Diagram) (h : Rows X) : Cover X (view Scores.initial X.length) := by
  have t (i) (g : Site X i) (x) : dim (line X i)<view Scores.initial X.length x i :=
    (dim_small (h i g.1 g.2)).trans_le (g.2.trans (by
      change X.length ≤ X.length+x+1;omega))
  refine ⟨?_,fun g => t _ g _,fun g l => l.trans (t _ g _),fun g _ _ _ => t _ g _⟩
  constructor
  · intro i _;exact Nat.zero_lt_succ _
  · intro i j _ _;exact le_rfl
  · intro i j e _;exact Nat.succ_lt_succ (Nat.add_lt_add_left e _)
  intro i j k _ _ _;rfl

theorem Cover.trim (h : Cover X F) (p : Y <+: X) : Cover Y F := by
  have e := Nat.succ_le_succ p.length_le
  refine ⟨⟨fun l => h.valid.diag (l.trans_le e),
    fun l m => h.valid.bound l (m.trans_le e),fun l m => h.valid.strict l (m.trans_le e),
    fun l m n => h.valid.same l m (n.trans_le e)⟩,?_,?_,?_⟩
  · intro i g
    rw [←lineInitial p g.2 g.1]
    exact h.cut (g.lift p)
  · intro i t g l
    rw [←lineInitial p g.2 g.1] at l ⊢
    exact h.ends (g.lift p) l
  intro i j side t g l u b
  rw [←lineInitial p g.2 g.1,←lineInitial p u.2 u.1] at b ⊢
  obtain ⟨m,d,t,a,f,q⟩ := b
  exact h.bridge (g.lift p) (l.trans_le p.length_le) (u.lift p)
    ⟨m,d,t,a,f,q.extend p⟩

theorem port_map {f : ℕ → ℕ} (a : Mapped f r s) (sh : Shape r n)
    (side : Bool) (l : i≤dim r) : pn s side i=f (pn r side i) := by
  cases side
  · exact a.val (by have := sh.within;unfold dim at l;omega)
  exact dst_map a sh l

theorem Straight.pn_bound (h : Straight X r n) (side : Bool) (l : t≤dim r) :
    pn r side t ≤ n := (h.pn_under side l).le

namespace Cut
local notation "C" => active X
local notation "P" => Line.pivot (active X)
local notation "L" => Line.minPt (active X)
local notation "N" => X.length
local notation "K" => dim (active X)
local notation "W" => IBLP.copy X
local notation "σ" => shiftPt X
variable (a : Cut X)
include a

theorem rank_cut (v : Cover X F) : K<F P N := by
  have h := v.cut (i:=N) ⟨Nat.zero_lt_of_lt a.room,le_rfl⟩
  rwa [activeLine] at h

theorem rank_dst (v : Cover X F) (l : t<K) : t<F ((C).dst t) N := by
  have h := v.ends (i:=N) (t:=t) ⟨Nat.zero_lt_of_lt a.room,le_rfl⟩ (by rw [activeLine];exact l)
  rwa [activeLine] at h

theorem valid_next (v : Cover X F) : (update X F).Valid ((W).length+1) := by
  rw [a.length,show N+(N-P)+1=N+1+(N-P) by omega]
  exact v.valid.copy a.room (Nat.lt_succ_self _) ⟨fun h => (Nat.lt_irrefl 0 h).elim,fun _ => a.rank_cut v⟩

theorem score_fixed (d : x<L) (l : P≤ i) : update X F (σ x) (σ i)=F x i := by
  rw [a.past d,a.strip l,update,Score.copy,if_neg (by have:=a.room;omega),
    if_pos (d.trans_le a.ctrl.minimum),Nat.add_sub_cancel]

theorem score_shift (d : P≤x) (l : P≤ i) : update X F (σ x) (σ i)=F x i := by
  rw [a.strip d,a.strip l,update,Score.copy,if_neg (by have:=a.room;omega),
    if_neg (by have:=a.room;omega),if_neg (by have:=a.room;omega),Nat.add_sub_cancel,
    Nat.add_sub_cancel,Score.updated_above le_rfl]

theorem score_cross (v : Cover X F) (l : P≤ i)
    (v0 : p≤t) (m : t<K) (n : p<F P i) : p < update X F ((C).dst t) (σ i) := by
  have g : P≤(C).dst t := a.top.lowHead.trans (a.top.back.between (Nat.zero_le _) m.le).le
  have f := a.rank_dst v m
  rw [a.strip l,update,Score.copy,if_neg (by have:=a.room;omega),if_neg (Nat.not_lt.mpr g),
    if_pos (a.top.tail m),Nat.add_sub_cancel,Score.seam,Score.updated_above le_rfl]
  simp [Score.cap]
  omega

theorem base_diag (v : Cover X F) (m : t<K) : t < F P P :=
  (m.trans (a.rank_cut v)).trans_le (v.valid.bound a.room (Nat.lt_succ_self _))

end Cut

#print axioms Cover.initial
#print axioms Cut.score_cross
end YNext
