import YNext.AllRates

/-! Strict physical ordering of the shifted and reused columns. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}

open OneY OneY.RootGeometry OneY.PairPTO.Native
variable {M N : Mountains} {F G J : Grid} {d : ℕ}

namespace Deal
variable {p : Deal}
namespace Pass
variable (s : Pass p X F G b)
local notation "K" => Block.mk X b
local notation "W" => expand X (b+1)
local notation "V" => expand X b
local notation "N₀" => p.edge b
local notation "L" => p.edge (b+1)
local notation "E" => p.new (b+1)
local notation "T₁" => p.moved (b+1)
local notation "Z" => grid p X b F G
local notation "P₀" => p.point (p.srcShape p.src)
local notation "P₁" => p.point (p.dstShape (p.edge b))
include s

omit s in
theorem from_old (l : j<N₀) :
    p.room (b+1) j=p.room b j := by
  rw [p.cut_new l,p.cut_new (l.trans (p.progress b))]

theorem line_old (l : j<N₀) (u : i≤p.room b j) (a : 0< i) :
    line W (Z j i)=line V (G j i) := by
  rw [kept l]
  exact lineInitial s.prior (s.prev.draw.below (Nat.lt_succ_of_lt l) u)
    ((s.prev.draw.col (Nat.lt_succ_of_lt l)).pos a u)

theorem line_seam (l : i<P₁) (a : 0< i) :
    line W (Z N₀ i)=line V (G N₀ i) := by
  rw [lent l]
  have u : i≤p.room b N₀ := by rw [p.last_new];omega
  exact lineInitial s.prior (s.prev.draw.below (Nat.lt_succ_self _) u)
    ((s.prev.draw.col (Nat.lt_succ_self _)).pos a u)

theorem new_end (u : j≤p.last) :
    Z (E j) (p.room (b+1) (E j))=(K).φ (F j (p.limit j)) := by
  rw [p.ports u]
  exact s.mark le_rfl

theorem new_start (j : ℕ) : Z (E j) 0=(K).φ (F j 0) := by
  have z := s.mark (i:=0) (Nat.zero_le (p.limit j))
  rwa [(T₁ _).zero] at z

theorem begin_high (l : p.src<j) (u : j≤p.last) :
    (V).length<Z (E j) 0 := by
  rw [s.new_start]
  have h := s.stage
  have e := (s.input.after l u (Nat.zero_le _)).le
  have m := (h.prior le_rfl e).length_le
  rw [h.before] at m
  exact m.trans_lt ((h.frontLength e) ▸ Nat.lt_succ_self _)

theorem tracks (l : y≤L) : Track W (Z y) (p.room (b+1) y) := by
  rcases lt_or_ge y N₀ with v|v
  · rw [kept v,from_old v]
    exact (s.prev.draw.col (Nat.lt_succ_of_lt v)).extend s.prior
  obtain ⟨j,_,u,rfl⟩ := p.cover v l
  rw [p.ports u]
  exact (s.column u).data

theorem bound (l : y≤L) : Z y (p.room (b+1) y) ≤ (W).length := by
  rcases lt_or_ge y N₀ with v|v
  · rw [kept v,from_old v]
    exact (s.prev.draw.lim (Nat.lt_succ_of_lt v)).trans s.prior.length_le
  obtain ⟨j,q,u,rfl⟩ := p.cover v l
  rw [s.new_end u]
  have e := s.in_zone q u (i:=p.limit j) le_rfl (by
    intro h;subst j;exact Nat.le_of_succ_le p.guide)
  exact s.stage.in_φ e.1 e.2

theorem beside (lt : x<y) (l : y≤L) : Z x (p.room (b+1) x)<Z y 0 := by
  rcases le_or_gt y N₀ with h|h
  · have q := lt.trans_le h
    rw [kept q,from_old q]
    rcases h.eq_or_lt with rfl|e
    · rw [lent (p.point_pos _)]
      exact s.prev.draw.sep lt (Nat.lt_succ_self _)
    rw [kept e]
    exact s.prev.draw.sep lt (Nat.lt_succ_of_lt e)
  obtain ⟨j,z,r,rfl⟩ := p.cover h.le l
  have t : p.src<j := z.lt_of_ne (by intro e;subst j;rw [p.overlap] at h;omega)
  rcases lt_or_ge x N₀ with a|a
  · rw [kept a,from_old a]
    exact (s.prev.draw.lim (Nat.lt_succ_of_lt a)).trans_lt (s.begin_high t r)
  obtain ⟨i,v,w,rfl⟩ := p.cover a (lt.le.trans l)
  have ij : i<j := by
    rw [p.forward v,p.forward z] at lt
    omega
  rw [s.new_end w,s.new_start]
  have u := (s.in_zone v w (i:=p.limit i) le_rfl (by
    intro e;subst i;exact Nat.le_of_succ_le p.guide)).1
  have c := (s.input.after t r (Nat.zero_le _)).le
  exact s.stage.toSetUp.strict (fun _ l => (u.not_gt l).elim) (fun _ l => (c.not_gt l).elim)
    (s.input.sheet.sep ij (Nat.lt_succ_of_le r))

theorem lines : Band.Lines W Z (L+1) (p.room (b+1)) :=
  ⟨fun l => s.tracks (Nat.le_of_lt_succ l),fun l => s.bound (Nat.le_of_lt_succ l),
    fun lt h => s.beside lt (Nat.le_of_lt_succ h)⟩

#print axioms lines

end Pass
end Deal
end YNext.Tower
