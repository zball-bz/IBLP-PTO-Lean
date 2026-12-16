import YNext.Cut

/-! A paid lower cell gives two pivot references of equal width,
even when the physical slot numbers in its two columns differ. -/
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
variable (p : Deal)


structure Link (p : Deal) (X : Diagram) (F : Grid) (j z x y : ℕ) : Prop where
  before : x<j
  positive : 0<y
  fit : y≤p.limit x
  large : 1<(line X (F j z)).period
  target : (line X (F j z)).pivot=F x y
  rate : ∀ b, (p.moved b x).inc (y-1)=(p.moved b j).inc (z-1)

theorem width_at (l : i≤p.depth) (u : 1≤t) (q : t≤B (p.srcShape j i)+1) (b : ℕ) :
    (p.moved b j).inc (pt (p.srcShape j) i t-1)=more (B (p.cut i)) (2*p.add b j i) (t-1) := by
  rw [show pt (p.srcShape j) i t-1=pt (p.srcShape j) i (t-1) by unfold pt;omega]
  exact (p.stable _ _).increment (Nat.lt_succ_of_le l) (by omega)

theorem no_charge (g : p.src<j) (q : Spare (p.srcShape j) p.depth i) (b : ℕ) :
    (p.moved b j).inc (i-1)=0 := by
  rcases q with rfl|⟨l,t,u,z,w,rfl,a⟩
  · exact (p.stable b j).unchanged (.inl rfl)
  rw [p.width_at u (by omega) w]
  rcases u.eq_or_lt with v|v
  · subst l;rw [p.gap_end,Nat.mul_zero,more_nil]
  rcases Nat.eq_zero_or_pos (p.add b j l) with e|e
  · rw [e,Nat.mul_zero,more_nil]
  have h := p.bump_lt e g
  have pos : 0<p.cut l := Nat.succ_pos _
  unfold more B at *
  split <;> omega

theorem paid_width (l : i≤p.depth) (u : j≤p.last) (e : Par p.old i t j x)
    (z : v=A t ∨ v=B (t+1)) (b : ℕ) :
    (p.moved b x).inc (pt (p.srcShape x) i v-1)=
    (p.moved b j).inc (pt (p.srcShape j) i v-1) := by
  have a := Nat.lt_succ_of_le u
  have s : t<p.srcShape x i := e.lo.trans_lt (p.good.size l (e.lt.trans a))
  have m : t<p.srcShape j i := e.hi.trans (p.good.size l a)
  have d : 1≤v ∧ v≤B (p.srcShape x i)+1 ∧ v≤B (p.srcShape j i)+1 := by
    unfold A B at *;omega
  rw [p.width_at l d.1 d.2.1,p.width_at l d.1 d.2.2]
  by_cases q : v-1+1=B (p.cut i)
  · have k : p.floor i≤t := by unfold cut A B at *;omega
    rw [p.copy_level e k b]
  simp [more,q]

variable {p}
namespace Input
variable (a : Input p X F)
include a

theorem link (u : j≤p.last) (pos : 0<z) (q : z≤p.limit j)
    (free : ¬Spare (p.srcShape j) p.depth z) :
    ∃ x y, Link p X F j z x y := by
  obtain ⟨l,t,v,f,b⟩ := Spare.classify pos (q.trans (p.short _)) free
  have w : t<(p.old l).height j := by
    rw [srcShape,shape_low v] at f;omega
  obtain ⟨x,e⟩ := (p.old l).parent_exists t j w
  have par : Par p.old l t j x := e
  have y : j=p.last → p.prior l t := by
    intro r;subst j
    rw [p.last_old] at q
    by_contra! h
    have hi := p.lead (Nat.lt_of_succ_lt f) p.both.2 h
    rw [beta_eq] at b
    have d := p.point_pos (p.srcShape p.last)
    omega
  have full := p.visible_old v.le u par y
  obtain ⟨α,β⟩ := a.sheet.read v.le (Nat.lt_succ_of_le u) full par
  have bnd : beta (p.srcShape x) l t+1≤p.limit x := by
    rw [p.cut_old (par.lt.trans_le u)]
    exact beta_fit v.le (par.lo.trans_lt
      (p.good.size v.le (par.lt.trans (Nat.lt_succ_of_le u))))
  have side := p.good.flow v.le (Nat.lt_succ_of_le u) par
  rcases b with rfl|rfl
  · rw [beta_eq] at bnd
    exact ⟨x,alpha (p.srcShape x) l t,par.lt,alpha_pos ..,by omega,
      α.large side,α.pivot side,fun b => p.paid_width v.le u par (.inl rfl) b⟩
  exact ⟨x,beta (p.srcShape x) l t,par.lt,beta_pos ..,by omega,
    β.large side,β.pivot side,fun b => p.paid_width v.le u par (.inr rfl) b⟩

theorem left (u : j≤p.last) (pos : 0<z) (q : z≤p.limit j) :
    (line X (F j z)).count≤2 ∨ (line X (F j z)).pivot<F j 0 := by
  have m := Nat.lt_succ_of_le u
  by_cases b : Spare (p.srcShape j) p.depth z
  · rcases a.sheet.clear m q b with h|h|⟨i,t,v,c,e⟩
    · exact .inl h
    · exact .inr (h.trans_le (a.base_le u))
    right
    rw [e]
    have h : t≤p.limit i := by rw [p.cut_old (v.trans_le u)];exact c.limit
    exact a.sheet.ord v m h (Nat.zero_le _)
  obtain ⟨i,t,h⟩ := a.link u pos q b
  right
  rw [h.target]
  exact a.sheet.ord h.before m h.fit (Nat.zero_le _)

theorem first_edge (b : ℕ) (l : p.point (p.srcShape p.src)≤ i) (q : i≤p.limit p.src) :
    Qedge (expand X (b+1)) (site X (b+1) (F p.src (i-1))) (site X (b+1) (F p.src i)) := by
  have h := a.stage b
  have hi := a.live p.sl.le q
  have lo : (active X).pivot≤F p.src i := by
    rw [a.pivot];exact (a.sheet.col p.root).le l q
  have u := (p.point_pos _).trans_le l
  have e := (a.sheet.col p.root).edge (i-1) (by omega)
  rw [Nat.sub_add_cancel u] at e
  have t := a.left p.sl.le u q
  have g : width ⟨X,b⟩ (F p.src i)=0 :=
    Exact.rate h lo hi (t.imp_right (fun z => .inl (by change _<(active X).minPt;rw [a.start];exact z)))
  have v := (Exact.same_iff h lo hi).mp g
  change Qedge _ (site X (b+1) (line X (F p.src i)).father) _ at v
  rw [e.father] at v
  exact v

end Input
end Deal
end YNext.Tower
