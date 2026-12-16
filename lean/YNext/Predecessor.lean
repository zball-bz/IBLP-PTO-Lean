import YNext.Window

/-! Every relevant slot either has an inert reference or points to
the same slot of a strict predecessor column. At the unique possible
growth slot, that predecessor belongs to the very same lower cone. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}

namespace Plan
variable {p : Plan}


structure Link (p : Plan) (X : Diagram) (F : ℕ→ℕ→ℕ) (j i x : ℕ) : Prop where
  before : x<j
  fit : i≤p.stop x
  large : 1<(line X (F j i)).period
  next : (line X (F j i)).pivot=F x i
  rate : i=p.seam → ∀ b, p.inc b x=p.inc b j

namespace Input
variable (a : Input p X F)
include a

theorem lower_at (l : j≤p.last) (pos : 0< i) (q : i≤p.stop j)
    (z : ¬free (p.L.height j) i) :
    ∃ x, Link p X F j i x := by
  let t := (i-3)/2
  have h : 2< i ∧ i≤B (p.L.height j) := by unfold free at z;omega
  have lt : t<p.L.height j := by unfold t;unfold B at h;omega
  have e : i=A t ∨ i=B (t+1) := by unfold t A B;omega
  have w : B (t+1)≤p.stop j := by
    apply p.low_ok lt
    intro r
    subst j
    cases u : p.upper with
    | true => exact .inl rfl
    | false =>
      rw [p.stop_last,p.lower_end u] at q
      right;unfold t;unfold B at q;omega
  obtain ⟨x,parent⟩ := p.L.parent_exists t j lt
  have v := a.sheet.low (i:=x) (t:=t) (Nat.lt_succ_of_le l) w parent
  have b := (p.L.row t).parent_left parent
  have fit : B (t+1) ≤ p.stop x := by
    rw [stop,p.span_left (b.trans_le l)]
    exact bound_low (P:=p.old) (p.L.parent_endpoint parent)
  have i_bound : i≤p.stop x := by rw [B_step] at fit e;omega
  have g : Vertical X (F x) (F j) i := e.elim (fun u => u.symm ▸ v.1) (fun u => u.symm ▸ v.2)
  refine ⟨x,b,i_bound,g.large,g.pivot,?_⟩
  intro eq b'
  exact p.parallel (t:=t) parent (by unfold seam B at eq;unfold t;omega) b'

theorem detail (l : j≤p.last) (pos : 0< i) (q : i≤p.stop j) :
    Quiet X p.old F p.cap j (F j i) ∨ ∃ x, Link p X F j i x := by
  by_cases h : free (p.L.height j) i
  · exact .inl (a.sheet.clear (Nat.lt_succ_of_le l) q h)
  exact .inr (a.lower_at l pos q h)

theorem base_le (l : j≤p.last) : F 0 0≤F j 0 := by
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · exact le_rfl
  exact (a.sheet.ord pos (Nat.lt_succ_of_le l) (Nat.zero_le _) (Nat.zero_le _)).le

theorem early (l : j≤p.last) (pos : 0< i) (q : i≤p.stop j) :
    (line X (F j i)).count≤2 ∨ (line X (F j i)).pivot<F j 0 := by
  rcases a.detail l pos q with (w|w|⟨u,t,b,_,s,e⟩)|⟨u,d⟩
  · exact .inl w
  · exact .inr (w.trans_le (a.base_le l))
  · right
    rw [e]
    have v : t≤p.stop u := by rw [stop,p.span_left (b.trans_le l)];exact s
    exact a.sheet.ord b (Nat.lt_succ_of_le l) v (Nat.zero_le _)
  right
  rw [d.next]
  exact a.sheet.ord d.before (Nat.lt_succ_of_le l) d.fit (Nat.zero_le _)

theorem first_edge (b : ℕ) (l : p.point p.floor≤ i) (q : i≤p.stop p.src) :
    Qedge (expand X (b+1)) (site X (b+1) (F p.src (i-1))) (site X (b+1) (F p.src i)) := by
  have h := a.stage b
  have hi := a.live p.sl.le q
  have lo : (active X).pivot≤F p.src i := by
    rw [a.pivot]
    exact (a.sheet.col p.root).le l q
  have u := (p.point_pos p.floor).trans_le l
  have e := (a.sheet.col p.root).edge (i-1) (by omega)
  rw [Nat.sub_add_cancel u] at e
  have t := a.early p.sl.le u q
  have g : width ⟨X,b⟩ (F p.src i)=0 :=
    Exact.rate h lo hi (t.imp_right (fun z => .inl (by change _<(active X).minPt;rw [a.start];exact z)))
  have v := (Exact.same_iff h lo hi).mp g
  change Qedge _ (site X (b+1) (line X (F p.src i)).father) _ at v
  rw [e.father] at v
  exact v

end Input
end Plan
end YNext.Band
