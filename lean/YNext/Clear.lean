import YNext.Ordered

/-! Free slots stay inert, including both spare positions of the
lower band and the upper guard. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}

namespace Plan
variable {p : Plan}


theorem Rules.free_preimage (r : Rules p R)
    (l : p.src≤j) (u : j≤p.last) (q : t≤p.atStep R (b+1) (p.new (b+1) j))
    (h : free (R.height (p.new (b+1) j)) t)
    (e : j=p.src → p.point (R.height (p.edge b))≤t) :
    ∃ i, i≤p.stop j ∧ free (p.L.height j) i ∧
      (j=p.src → p.point p.floor≤ i) ∧ t=p.stretch (b+1) j i := by
  rw [r.ports u] at q
  rw [r.cut b] at e
  by_cases grow : p.inc (b+1) j=0
  · rw [p.no_inc grow] at q
    refine ⟨t,q,?_,?_,(p.no_inc grow _).symm⟩
    · by_cases last : j=p.last ∧ p.upper=false
      · obtain ⟨rfl,z⟩ := last
        rw [p.last_at,r.end_low z _] at h
        rw [p.stop_last,p.lower_end z] at q
        have s := B_le (p.small_pay z).1
        exact ⟨h.1,.inl (h.2.resolve_right (by omega))⟩
      have y : j=p.last → p.upper=true := by
        intro v
        cases w : p.upper with
        | true => rfl
        | false => exact (last ⟨v,w⟩).elim
      rw [r.height u y,grow,Nat.add_zero] at h;exact h
    intro w;exact (Nat.le_add_right _ _).trans (e w)
  have pos := Nat.pos_of_ne_zero grow
  have co := p.inc_pos pos
  have up := co.1
  rw [r.height u (fun _ => up)] at h
  rcases h with ⟨z,a|a⟩
  · have f : p.stretch (b+1) j t=t := lift_low (by unfold seam B;omega)
    have m : t≤p.stop j := by
      by_contra! v
      exact (lift_strict (a:=p.seam) (d:=2*p.inc (b+1) j) v).not_ge
        (f.le.trans q)
    refine ⟨t,m,⟨z,.inl a⟩,fun w => (Nat.le_add_right _ _).trans (e w),f.symm⟩
  have g : p.seam+2*p.inc (b+1) j≤t := by
    rcases l.eq_or_lt with v|v
    · subst j
      have c := e rfl
      rw [point,if_pos up] at c
      unfold seam H at *;omega
    have c := p.cone_lt co v
    unfold B at a;unfold seam B;omega
  let i := t-2*p.inc (b+1) j
  have mark : p.stretch (b+1) j i=t := by
    rw [stretch,lift_high (by unfold i;omega)];unfold i;omega
  have lim : i≤p.stop j := by
    by_contra! v
    have a : p.stretch (b+1) j (p.stop j)<p.stretch (b+1) j i := lift_strict v
    rw [mark] at a;omega
  refine ⟨i,lim,?_,?_,mark.symm⟩
  · unfold free B i;unfold B at a;omega
  intro w;subst j
  have a := e rfl
  unfold i;omega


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

theorem clear_before (y0 : y≤N) (e : t≤p.atStep R b y) (h : free (R.height y) t)
    (eq : line W (S y t)=line V (G y t)) :
    Quiet W R S p.cap y (S y t) := by
  have q := s.prev.sheet.clear (Nat.lt_succ_of_le y0) e h
  unfold Quiet at *
  rw [eq,s.first,←s.prev.first]
  rcases q with q|q|⟨x,i,l,u,r,a⟩
  · exact .inl q
  · exact .inr (.inl q)
  exact .inr (.inr ⟨x,i,l,u,r,by rw [kept (l.trans_le y0)];exact a⟩)

theorem clear_at (l : p.src≤j) (u : j≤p.last) (q : i≤p.stop j)
    (h : free (p.L.height j) i) (e : j=p.src → p.point p.floor≤ i) :
    Quiet W R S p.cap (E j) (S (E j) (T j i)) := by
  have v := s.input.sheet.clear (Nat.lt_succ_of_le u) q h
  obtain ⟨a,z⟩ := s.in_zone l u q e
  have step : (line W ((K).φ (F j i))).pivot=(K).φ (line X (F j i)).pivot :=
    Exact.forward_pivot s.stage a z
  rw [s.mark q]
  unfold Quiet
  rcases v with g|g|⟨x,t,k,c,t0,eq⟩
  · exact .inl (Exact.forward_thin s.stage a z g)
  · right;left
    rw [step,s.first]
    have m : (line X (F j i)).pivot<(K).A :=
      g.trans_le (by change _≤(active X).minPt;rw [s.input.start];exact s.input.base_le p.sl.le)
    rw [s.stage.old _ m]
    exact g
  right;right
  have lt := k.trans_le u
  have w : t≤p.stop x := by rw [stop,p.span_left lt];exact t0
  refine ⟨E x,T x t,p.new_lt k _,?_,s.rules.exposed lt t0,?_⟩
  · rw [s.rules.height lt.le (by omega)]
    exact p.inert_stays c _
  rw [step,s.mark w]
  exact congrArg (K).φ eq

theorem clear (l : y≤L) (q : t≤p.atStep R (b+1) y) (h : free (R.height y) t) :
    Quiet W R S p.cap y (S y t) := by
  rcases lt_or_ge y N with v|v
  · rw [from_old v] at q
    exact s.clear_before v.le q h (s.line_old v q h.1)
  obtain ⟨j,z,r,rfl⟩ := p.cover v l
  by_cases a : j=p.src ∧ t<p.point (R.height N)
  · obtain ⟨rfl,c⟩ := a
    rw [p.overlap] at h ⊢
    exact s.clear_before le_rfl (by rw [atStep,p.span_last];omega) h (s.line_seam c h.1)
  obtain ⟨i,w,f,e,rfl⟩ := s.rules.free_preimage z r q h (by
    intro e;exact le_of_not_gt (fun g => a ⟨e,g⟩))
  exact s.clear_at z r w f e

#print axioms clear
end BlockStep
end Plan
end YNext.Band
