import YNext.Mixed

/-! Closure of covers under a full raw copy. The last physical row
is exempt from the auxiliary bridge demands. Its relocated image is
again the last row, with exactly the same interface count. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open OneY.PairPTO (Score Scores)
variable {F G : Score} {side : Bool}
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

theorem both_bridge (v : Cover X F) (l : P≤ i) (b : i<N) (s : P≤j) (h : j≤N)
    (z : Bridge W (line W (σ i)) (σ i) (line W (σ j)) side t) :
    dim (line W (σ i)) < update X F (pn (line W (σ j)) side t) (σ i) := by
  have r := a.row (a.live l b.le)
  have f := a.row (a.live s h)
  have g := a.face l b.le
  have w := a.face s h
  rw [Bridge,dim_map g,dim_map w] at z
  obtain ⟨d,k,o,y,m,u⟩ := z
  rw [dim_map g,port_map w f.sh side o]
  rw [port_map w f.sh side o] at m u
  rw [g.pivot r.sh,port_map w f.sh side (k.le.trans o)] at y
  have e : (line X i).pivot=pn (line X j) side (dim (line X i)) :=
    a.send_eq (a.send_dom r.root l b.le) (a.dom s h (f.pn_mem side (k.le.trans o))) y
  have q := a.dom s h (f.pn_mem side o)
  have lt : pn (line X j) side t< i := by
    by_contra! n
    rw [a.strip (l.trans n),a.strip l] at m
    omega
  by_cases p : P≤pn (line X j) side t
  · rw [a.score_shift p l]
    exact v.bridge (a.live l b.le) b (a.live s h)
      ⟨d,k,o,e,lt,a.back_inside u p l b.le⟩
  rcases a.cases_low q (Nat.lt_of_not_ge p) with fixed|⟨j',e',q'⟩
  · rw [a.score_fixed fixed l]
    rw [a.past fixed] at u
    exact v.bridge (a.live l b.le) b (a.live s h)
      ⟨d,k,o,e,lt,(a.old_below u l b.le (Nat.lt_of_not_ge p)).trans (a.allUnder l b.le)⟩
  obtain ⟨b',r'⟩ := a.moved_position s h o q'.symm e'
  have eq := e.trans (r' _ k.le)
  have lo : L ≤ (line X i).pivot := by
    rw [eq]
    exact (a.top.frontTrack.between (Nat.zero_le _) (by omega)).le
  have hi : (line X i).pivot<P :=
    eq.trans_lt (a.top.frontTrack.strict (j:=K) (by omega) le_rfl)
  rw [←q',a.maps e'.le]
  exact a.score_cross v l (k.le.trans b') e' (a.crossing_cut v l b.le d lo hi)

theorem bridges_next (v : Cover X F) (g : Site W i) (e : i<(W).length)
    (p : Site W j) (h : Bridge W (line W i) i (line W j) side t) :
    dim (line W i) < update X F (pn (line W j) side t) i := by
  rcases a.old_or_new g with ⟨z,b⟩|⟨m,l,b,rfl⟩
  · rw [a.kept z.1 b] at h ⊢
    rcases a.old_or_new p with ⟨w,c⟩|⟨j,d,f,rfl⟩
    · rw [a.kept w.1 c] at h ⊢
      obtain ⟨p,y,k,o,r,s⟩ := h
      rw [update,Score.copy_internal b]
      exact v.bridge z b w ⟨p,y,k,o,r,a.early_path s b⟩
    exact a.later_bridge v z b d f h
  rw [a.length,a.strip l] at e
  have m' : m<N := by omega
  rcases a.old_or_new p with ⟨z,c⟩|⟨j,r,d,rfl⟩
  · rw [a.kept z.1 c] at h ⊢
    exact a.earlier_bridge v l m' z c h
  exact a.both_bridge v l m' r d h

theorem cover (v : Cover X F) : Cover W (update X F) :=
  ⟨a.valid_next v,fun g => a.cut_next v g,fun g h => a.ends_next v g h,
    fun g e p h => a.bridges_next v g e p h⟩

#print axioms both_bridge
#print axioms cover
end Cut
end YNext
