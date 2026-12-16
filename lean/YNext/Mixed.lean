import YNext.Basic

/-! In a bridge whose generating chain and receiving row are on
opposite sides of the seam, the position in the moved interval must
be exact. No assumptions are made on which chain was created first. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open OneY.PairPTO (Score Scores)
variable {F G : Score} {side : Bool}

theorem Track.offset {f g : ℕ → ℕ} (h : Track X f m) (k : Track X g n)
    (endAt : f m=g n) (first : f i=g j) (p : i≤m) (q : j≤n) : m-i=n-j := by
  rcases le_total (m-i) (n-j) with l|l
  · have x := h.align k endAt p (show n-(m-i)≤n by omega) (by omega)
    have e := k.equal q (Nat.sub_le _ _) (first.symm.trans x)
    omega
  have x := k.align h endAt.symm q (show m-(n-j)≤m by omega) (by omega)
  have e := h.equal p (Nat.sub_le _ _) (first.trans x)
  omega

theorem Straight.port_order (a : Straight X r n) (b : Bool)
    (p : i<t) (l : t≤dim r) : pn r b i < pn r b t :=
  (a.chain b).strict p l

end YNext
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

theorem match_back (g : Site X j) (p : i<t) (l : t≤dim (line X j))
    (e : pn (line X j) side i=(C).dst i) (u : i<K)
    (h : pn (line X j) side t<N) (m : Under X (pn (line X j) side t) N) :
    t<K ∧ pn (line X j) side t=(C).dst t := by
  have w := (a.row g).chain side
  have d := w.strict p l
  have b := (a.top.back.between (Nat.zero_le _) u.le).le
  obtain ⟨y,v,f⟩ := a.top.back.index (by rw [a.top.tip];exact m) (by omega)
  have hy : i≤y := by
    by_contra! n
    have x := a.top.back.strict n u.le
    omega
  have ty := (w.slice l).offset (a.top.back.slice v) f.symm e p.le hy
  obtain rfl : y=t := by omega
  exact ⟨v.lt_of_ne (fun eq => h.ne (f.symm.trans ((congrArg (C).dst eq).trans a.top.tip))),f.symm⟩

theorem earlier_fixed (l : P≤ i) (b : i≤N) (s : Site X j) (h : j<N)
    (p : m<t) (q : t≤dim (line X j)) (e : pn (line X j) side m<L)
    (k : Under W (pn (line X j) side t) (σ i)) :
    pn (line X j) side t<P := by
  let r := a.row s
  have y := r.pn_under side q
  have z := y.le.trans_lt h
  rcases Nat.eq_zero_or_pos K with g|g
  · exact ((a.boundary_zero z g).mp (a.seam_at k l b z.le)).1
  by_contra! d
  have w := (r.chain side).slice q
  have u := (w.between (Nat.zero_le _) p.le).le.trans_lt e
  obtain ⟨j',v,o,f⟩ := a.reaches w y (d.trans y.le) h.le u (a.ctrl.minimum.trans d)
  exact a.block g (d.trans y.le) h.le (f ▸ r.touch v (o.trans q))

theorem earlier_bridge (v : Cover X F) (l : P≤ i) (b : i<N)
    (s : Site X j) (h : j<N)
    (z : Bridge W (line W (σ i)) (σ i) (line X j) side t) :
    dim (line W (σ i))<update X F (pn (line X j) side t) (σ i) := by
  have r := a.row (a.live l b.le)
  rw [Bridge,dim_map (a.face l b.le),(a.face l b.le).pivot r.sh] at z
  obtain ⟨g,p,q,e,_,u⟩ := z
  rw [dim_map (a.face l b.le)]
  have o := (a.row s).port_order side p q
  have n := ((a.row s).pn_bound side q).trans_lt h
  have t0 := a.before_seam (a.dom l b.le (r.left (by
    rw [r.count];unfold dim;omega : (line X i).count-1 ≤ _))) (e.trans_lt (o.trans n))
  by_cases f : (line X i).pivot<L
  · rw [a.past f] at e
    have w := a.earlier_fixed l b.le s h p q (e.symm.trans_lt f) u
    have a0 := (a.old_below u l b.le w).trans (a.allUnder l b.le)
    have need := v.bridge (side:=side) (t:=t) (a.live l b.le) b s
      ⟨g,p,q,e,w.trans_le l,a0⟩
    rw [a.strip l,update,Score.copy,if_neg (by have:=a.room;omega),if_pos w,Nat.add_sub_cancel]
    exact need
  have d := Nat.le_of_not_gt f
  obtain ⟨k,_,r0⟩ := a.source_position l b.le g d t0
  rw [r0,a.maps k.le] at e
  obtain ⟨y,z⟩ := a.match_back s p q e.symm k n (a.bounds u l b.le n)
  rw [z]
  exact a.score_cross v l p.le y (a.crossing_cut v l b.le g d t0)

theorem from_chain (s : Site X i) (q : 0<dim (line X i)) (e : (line X i).pivot=(C).dst t)
    (p : dim (line X i) ≤ t) (l : t<K) : dim (line X i)=t := by
  have m := (a.cuts s q).1
  rw [Matches,e,(a.dist (q.trans_le p) l).1] at m
  omega

theorem later_bridge (v : Cover X F) (s : Site X i) (h : i<N)
    (l : P≤j) (b : j≤N)
    (z : Bridge W (line X i) i (line W (σ j)) side t) :
    dim (line X i)<update X F (pn (line W (σ j)) side t) i := by
  have a0 := a.live l b
  have r := a.row a0
  have y := a.face l b
  rw [Bridge,dim_map y] at z
  obtain ⟨g,p,q,e,m,f⟩ := z
  rw [port_map y r.sh side (p.le.trans q)] at e
  rw [port_map y r.sh side q] at m f ⊢
  rw [update,Score.copy_internal h]
  have tr := r.chain side
  have can := a.dom l b (r.pn_mem side q)
  have bound := a.before_seam can (m.trans h)
  rcases a.cases_low can bound with u|⟨k,w,o⟩
  · have v' := (tr.strict p q).trans u
    rw [a.past v'] at e
    rw [a.past u] at m f ⊢
    exact v.bridge s h a0 ⟨g,p,q,e,m,a.early_path f h⟩
  obtain ⟨x,tags⟩ := a.moved_position l b q o.symm w
  rw [tags _ p.le,a.maps (by omega)] at e
  have d := a.from_chain s g e (by omega) (by omega)
  obtain rfl : k=t := by omega
  rw [←o,a.maps w.le] at m f ⊢
  rw [Nat.sub_self,Nat.zero_add] at e
  have need := v.bridge (j:=N) (side:=true) (t:=k) s h
    ⟨Nat.zero_lt_of_lt a.room,le_rfl⟩ (by rw [activeLine];exact ⟨g,p,w.le,e,m,a.early_path f h⟩)
  rw [activeLine] at need
  exact need

#print axioms earlier_bridge
#print axioms later_bridge
end Cut
end YNext
