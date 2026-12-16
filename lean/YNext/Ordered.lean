import YNext.Rates

/-! The new physical grid, including its incomplete final column.
No ordering is required of unselected physical rows between columns. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}

namespace Plan
variable {p : Plan}

namespace BlockStep
variable (s : BlockStep p X F R G b)
local notation "K" => Block.mk X b
local notation "W" => expand X (b+1)
local notation "V" => expand X b
local notation "N" => p.edge b
local notation "L" => p.edge (b+1)
local notation "E" => p.new (b+1)
local notation "T" => p.stretch (b+1)
local notation "S" => stitch p R X b F G
include s


theorem in_zone (l : p.src≤j) (u : j≤p.last) (q : i≤p.stop j)
    (post : j=p.src → p.point p.floor≤ i) :
    (K).P≤F j i ∧ F j i<(K).X.length := by
  refine ⟨?_,s.input.live u q⟩
  rcases l.eq_or_lt with v|v
  · subst j
    change (active X).pivot≤_
    rw [s.input.pivot]
    exact (s.input.sheet.col p.root).le (post rfl) q
  exact (s.input.after v u q).le

omit s in
theorem from_old (l : j<N) :
    p.atStep R (b+1) j=p.atStep R b j := by
  rw [atStep,atStep,p.span_left l,p.span_left (l.trans (p.progress b))]

theorem line_old (l : j<N) (u : i≤p.atStep R b j) (a : 0< i) :
    line W (S j i)=line V (G j i) := by
  rw [kept l]
  exact lineInitial s.prior (s.prev.sheet.below (Nat.lt_succ_of_lt l) u)
    ((s.prev.sheet.col (Nat.lt_succ_of_lt l)).pos a u)

theorem line_seam (l : i<p.point (R.height N)) (a : 0< i) :
    line W (S N i)=line V (G N i) := by
  rw [lent l]
  have u : i≤p.atStep R b N := by rw [atStep,p.span_last];omega
  exact lineInitial s.prior (s.prev.sheet.below (Nat.lt_succ_self _) u)
    ((s.prev.sheet.col (Nat.lt_succ_self _)).pos a u)

theorem new_end (u : j≤p.last) :
    S (E j) (p.atStep R (b+1) (E j))=(K).φ (F j (p.stop j)) := by
  rw [s.rules.ports u]
  exact s.mark le_rfl

theorem new_start (j : ℕ) : S (E j) 0=(K).φ (F j 0) := by
  have z := s.mark (i:=0) (Nat.zero_le (p.stop j))
  rwa [p.zero_in] at z

theorem begin_high (l : p.src<j) (u : j≤p.last) :
    (V).length<S (E j) 0 := by
  rw [s.new_start]
  have h := s.stage
  have e := (s.input.after l u (Nat.zero_le _)).le
  have m := (h.prior le_rfl e).length_le
  rw [h.before] at m
  exact m.trans_lt ((h.frontLength e) ▸ Nat.lt_succ_self _)

theorem tracks (l : y≤L) : Track W (S y) (p.atStep R (b+1) y) := by
  rcases lt_or_ge y N with v|v
  · rw [kept v,from_old v]
    exact (s.prev.sheet.col (Nat.lt_succ_of_lt v)).extend s.prior
  obtain ⟨j,_,u,rfl⟩ := p.cover v l
  rw [s.rules.ports u]
  exact (s.column u).data

theorem bound (l : y≤L) : S y (p.atStep R (b+1) y) ≤ (W).length := by
  rcases lt_or_ge y N with v|v
  · rw [kept v,from_old v]
    exact (s.prev.sheet.lim (Nat.lt_succ_of_lt v)).trans s.prior.length_le
  obtain ⟨j,q,u,rfl⟩ := p.cover v l
  rw [s.new_end u]
  have e := s.in_zone q u (i:=p.stop j) le_rfl (by
    intro h;subst j;exact Nat.le_of_succ_le p.root_size)
  exact s.stage.in_φ e.1 e.2

theorem beside (lt : x<y) (l : y≤L) : S x (p.atStep R (b+1) x)<S y 0 := by
  rcases le_or_gt y N with h|h
  · have q := lt.trans_le h
    rw [kept q,from_old q]
    rcases h.eq_or_lt with rfl|e
    · rw [lent (p.point_pos _)]
      exact s.prev.sheet.sep lt (Nat.lt_succ_self _)
    rw [kept e]
    exact s.prev.sheet.sep lt (Nat.lt_succ_of_lt e)
  obtain ⟨j,z,r,rfl⟩ := p.cover h.le l
  have t : p.src<j := z.lt_of_ne (by intro e;subst j;rw [p.overlap] at h;omega)
  rcases lt_or_ge x N with a|a
  · rw [kept a,from_old a]
    exact (s.prev.sheet.lim (Nat.lt_succ_of_lt a)).trans_lt (s.begin_high t r)
  obtain ⟨i,v,w,rfl⟩ := p.cover a (lt.le.trans l)
  have ij : i<j := by
    rw [p.forward v,p.forward z] at lt
    omega
  rw [s.new_end w,s.new_start]
  have u := (s.in_zone v w (i:=p.stop i) le_rfl (by
    intro e;subst i;exact Nat.le_of_succ_le p.root_size)).1
  have c := (s.input.after t r (Nat.zero_le _)).le
  exact s.stage.toSetUp.strict (fun _ l => (u.not_gt l).elim) (fun _ l => (c.not_gt l).elim)
    (s.input.sheet.sep ij (Nat.lt_succ_of_le r))

theorem lines : Lines W S (L+1) (p.atStep R (b+1)) :=
  ⟨fun l => s.tracks (Nat.le_of_lt_succ l),fun l => s.bound (Nat.le_of_lt_succ l),
    fun lt h => s.beside lt (Nat.le_of_lt_succ h)⟩

#print axioms lines
end BlockStep
end Plan
end YNext.Band
