import ReplayBlock.Walls

/-! Close the induction on segments. This includes the joint at
the last point of the preceding segment, which is not a station. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Tower (Warp)
variable {m u v w i j r s t x y z n l : ℕ} {D : Layout m} {B : Book} {k : Block}

theorem forward_many (h : AtBlock k) (lo : k.P≤x) (hi : x<k.X.length)
    (a : 1 < (k.row x).count) : 1 < (line (out k) (k.φ x)).count := by
  rcases lt_or_ge 2 (k.row x).count with t|t
  · exact (by decide : 1<2).trans (forward_count h lo hi t)
  have w := (h.trivial_row lo hi t).2
  have q : (k.full x).count=(k.row x).count := w ▸ (h.mapped lo hi).count
  rw [h.foundation lo hi]
  rcases Nat.eq_or_lt_of_le (h.full_row lo hi).1.pos with l|l
  · have d : k.pad x=[] := by rw [Block.padEq,IBLP.gap,if_pos (Or.inl l.symm)]
    rw [d,nativeEmpty,q];exact a
  rw [(h.actual_family lo hi l).count (Nat.zero_le _),q,Nat.add_zero]
  exact a

theorem span_two (m) (a : Warp) : span m a 2=2 := by
  rw [←wall_zero m,span_wall,a.zero]

namespace Higher
variable (h : Higher D B v)
local notation "N" => (Page.stop (B v))
local notation "V" => D.cols B v
local notation "E" => D.dest B
local notation "A" => E (D.level v)
include h

theorem later : Later E (D.level v) := by
  have e := h.here.path.final.profile.later h.pos
  have t := (cell_pos m 1 m).trans_le h.here.path.long
  have g := h.base_row ((by decide : 1≤2).trans t.le)
  rw [span_lo _ _ (by decide)] at g
  constructor
  · rw [g]
    apply YNext.Exact.forward_thin h.here.block (h.high (by omega)) (h.before (by omega))
    rw [←h.current (by decide) (by omega)]
    exact e.header
  obtain ⟨u,b,d,f⟩ := e.base
  have q := h.base_row t.le
  rw [span_two] at q
  refine ⟨D.level u,D.level_mono b,?_,?_⟩
  · rw [q]
    apply forward_many h.here.block (h.high t.le) (h.before t.le)
    rw [←h.current (by decide) t.le]
    exact d
  have o := (cell_pos m 1 m).trans_le (h.here.path.before b).profile.long
  have c := (h.through _ b).atN le_rfl _ o.le (fun _ => o)
  rw [span_two] at c
  rw [q,YNext.Exact.forward_pivot h.here.block (h.high t.le) (h.before t.le),
    ←h.current (by decide) t.le,f,c]

theorem segment : Segment m E (out D.block) (D.level v) (A).stop :=
  ⟨⟨h.whole,fun e => False.elim ((Nat.ne_of_gt (h.pos.trans_le (D.level_mono.id_le _))) e),
    fun _ => h.later,fun _ _ p t _ => h.ordinary_new p t,fun _ p => h.final_new p⟩,h.physical⟩

theorem trail : Trail m E (out D.block) (D.level v) (A).stop := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  have b := Nat.le_of_lt_succ h.new
  have y := h.through v (Nat.lt_succ_self _)
  have f : D.level (v+1)=D.level v+1 := by
    rw [D.new b,D.new (Nat.le_succ_of_le b)];omega
  have p := h.segment
  have e : (E (D.level v)).atN (E (D.level v)).stop =
      (E (D.level (v+1))).atN 0 := by
    have a := h.point (Nat.zero_le _)
    rw [span_lo _ _ (by decide)] at a
    rw [y.stop _ le_rfl,y.atN le_rfl _ le_rfl (fun z => (z.not_ge b).elim),
      h.here.path.join _ (Nat.lt_succ_self _),a]
  rw [f] at p e ⊢
  exact y.path.extend rfl (.refl ..) (D.closed _ (D.now.symm.trans_le (D.level_mono.monotone b))) p e

theorem chart : Chart D B v := by
  refine ⟨⟨h.here.seam.prior,h.here.stop,?_⟩,h.trail,?_,?_⟩
  · intro s u i w j f d p t
    rcases p.eq_or_lt with rfl|l
    · exact (h.transmits d t).edge
    exact (h.through _ l).edges d le_rfl t
  · intro u l i t z
    rcases l.eq_or_lt with rfl|e
    · exact h.point t
    exact (h.through _ e).atN le_rfl _ t z
  intro u i w j f p t
  rcases p.eq_or_lt with rfl|l
  · intro a
    have b : peak m j ≤ (B w).stop := by rw [wall_peak] at a;omega
    exact (h.transmits t b).extra rfl a
  exact (h.through _ l).extra le_rfl t

end Higher

theorem Mounted.chart (a : Mounted D B l) : Chart D B l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    rcases a.active.eq_or_lt with e|e
    · rw [←e];exact a.base_chart
    apply Higher.chart
    refine ⟨a,e,?_⟩
    intro u b
    rcases lt_or_ge u D.base with y|y
    · exact a.base_chart.trimmed y.le
    exact ih u b (a.drop y b.le)

#print axioms Mounted.chart
end GapStudy.Station
