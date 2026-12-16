import YNext.Past

/-! Lift a pair of lower positions. Inside a widened interval each
fresh pair is supplied by successive members of the old alpha family.
The copied beta remains the rightmost beta of the enlarged interval. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}

variable {f g f' g' : ℕ→ℕ} {d e : ℕ}

theorem align_low (a : Aligned k g g' (B (q+1)) (2*e) n)
    (l : B (t+1)≤n) (d_eq : q≤t → d=e) :
    Aligned k g g' (B (q+1)) (2*d) (B (t+1)) := by
  intro i h j b
  have v := a i (h.trans l) j
  rcases lt_or_ge t q with u|u
  · have z : i+1<B (q+1) := by unfold B at *;omega
    rw [more,if_neg z.ne] at v b
    rw [lift_low (Nat.lt_of_succ_lt z)] at v ⊢
    exact v b
  rw [d_eq u] at b ⊢
  exact v b

theorem move_low_pair (h : AtBlock k)
    (va : Vertical k.X f g (A t)) (vb : Vertical k.X f g (B (t+1)))
    (la : k.P≤g (A t)) (lb : k.P≤g (B (t+1)))
    (ha : g (A t)<k.X.length) (hb : g (B (t+1))<k.X.length)
    (left : Stretch k f f' (B (q+1)) (2*d) (B (t+1)+1))
    (right : Aligned k g g' (B (q+1)) (2*d) (B (t+1)))
    (early : t<q → u=t)
    (hit : t=q → t≤u ∧ u≤t+d)
    (late : q<t → u=t+d) :
    Vertical (out k) f' g' (A u) ∧ Vertical (out k) f' g' (B (u+1)) := by
  have first (j) (e : j≤more (B (q+1)) (2*d) (A t)) :=
    va.grow h la ha (left.slice (by rw [B_step];omega))
      (fun i l => right i (by rw [B_step];omega)) e
  have last := vb.grow h lb hb left right (Nat.zero_le _)
  rw [Nat.add_zero] at last
  rcases lt_trichotomy t q with l|l|l
  · rw [early l]
    have a := first 0 (Nat.zero_le _)
    rw [lift_low (by unfold A B;omega),Nat.add_zero] at a
    rw [lift_low (by unfold B;omega)] at last
    exact ⟨a,last⟩
  · subst t
    obtain ⟨lo,hi⟩ := hit rfl
    have at_alpha (j : ℕ) (z : j≤2*d) : Vertical (out k) f' g' (A q+j) := by
      have v := first j (by rw [more,if_pos (B_step q).symm];exact z)
      rwa [lift_low (by rw [B_step];omega : A q<B (q+1))] at v
    refine ⟨?_,?_⟩
    · rw [show A u=A q+2*(u-q) by unfold A B;omega]
      exact at_alpha _ (by omega)
    rcases hi.eq_or_lt with eq|lt
    · rw [lift_high le_rfl] at last
      rw [show B (u+1)=B (q+1)+2*d by unfold B;omega]
      exact last
    rw [show B (u+1)=A q+(2*(u-q)+1) by unfold A B;omega]
    exact at_alpha _ (by omega)
  have e := late l
  have a := first 0 (Nat.zero_le _)
  rw [lift_high (by unfold A B;omega),Nat.add_zero] at a
  rw [lift_high (by unfold B;omega)] at last
  rw [show A u=A t+2*d by unfold A B;omega,show B (u+1)=B (t+1)+2*d by unfold B;omega]
  exact ⟨a,last⟩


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


theorem lower_new (v : p.src≤j) (u : j≤p.last)
    (cut : j=p.src → p.upper=false ∧ p.slot≤t)
    (endAt : j=p.last → p.upper=true ∨ t<p.slot)
    (old : p.old.low (p.back (b+1) j t) j=some i) :
    Lower W S (E i) (E j) t := by
  let r := p.back (b+1) j t
  have root : (p.L.row r).parent j=some i := old
  have lt := (p.L.row r).parent_left root
  have lead := lt.trans_le u
  have end_t : r<p.L.height j := p.L.parent_source root
  have r0 : r≤p.L.height i := p.L.parent_endpoint root
  have e := p.back_bounds (b+1) j t
  have z : r≤t := e.1
  have y := p.low_ok end_t (fun a => (endAt a).imp_right (fun w => z.trans_lt w))
  have q : A r≤B (r+1) := by rw [B_step];omega
  have mid : j=p.src → p.point p.floor≤A r := by
    intro q
    obtain ⟨w,h⟩ := cut q
    rw [point,if_neg (by rw [w];decide),show r=t from p.back_eq (p.inc_off w _ _) t]
    unfold A B;omega
  obtain ⟨la,ha⟩ := s.in_zone v u (q.trans y) mid
  obtain ⟨lb,hb⟩ := s.in_zone v u y (fun a => (mid a).trans q)
  have sh : B (r+1)+1≤p.stop i := by
    rw [stop,p.span_left lead]
    change _≤H (p.L.height i+1)+p.cap
    unfold H B;omega
  have h := s.aligned v (fun a => (cut a).1)
  have tg := align_low (q:=p.floor) h y (d:=p.inc (b+1) i) (fun l => p.parallel old l _)
  obtain ⟨va,vb⟩ := s.input.sheet.low (Nat.lt_succ_of_le u) y old
  refine move_low_pair (u:=t) s.stage va vb la lb ha hb
    ((s.column lead.le).slice sh) tg (fun l => (e.2.1 l).symm) ?_ ?_
  · intro a
    rw [p.parallel old (le_of_eq a.symm)]
    rw [a]
    exact e.2.2.1 a
  intro a
  rw [p.parallel old a.le]
  exact e.2.2.2 a

theorem lower (l : y≤L) (q : B (t+1)≤p.atStep R (b+1) y) (e : R.low t y=some x) :
    Lower W S x y t := by
  rcases s.rules.low_split l q e with ⟨h,u⟩|⟨j,i,v,u,rfl,rfl,c,z,h⟩
  · exact s.lower_before h u e
  exact s.lower_new v u c z h

#print axioms lower
end BlockStep
end Plan
end YNext.Band
