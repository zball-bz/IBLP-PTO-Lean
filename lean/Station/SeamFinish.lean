import Station.SeamRows

namespace GapStudy.Station.Seam
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
variable {m s t c i j n u v w x y d : ℕ} {B E : Book} {k : Block} {f F : Fn}
variable (a : Seam m B E u v c s n d F k)
local notation "M" => glued m B E u v c s n d F k
include a

theorem drift : Drift m B M u v n F := by
  refine ⟨fun _ h => (a.prior_eq h).symm,a.levels,a.zero,?_⟩
  intro t w i j f p b h
  rcases lt_or_ge (cell m j t) (cell m c s) with l|l
  · have y := a.low p l
    have r := a.low_slot l
    rw [span_cell _ _ _ p.wire.grade] at r
    exact ⟨fun e => (y.1 e).move (a.front.low r),fun e => (y.2 e).move (a.front.low r)⟩
  rcases p.wire.levels.eq_or_lt with rfl|e
  · exact ⟨fun _ => (a.flat p l b).edge,fun h => (Nat.lt_irrefl _ h).elim⟩
  exact ⟨fun t => (e.ne t).elim,fun _ => (a.raised p e l b (h e)).edge⟩

theorem detach (l : F c ≤ i) : ∃ j, c≤j ∧ i=F j := by
  rw [a.tail _ le_rfl] at l
  refine ⟨i-d,by omega,?_⟩
  rw [a.tail _ (by omega)];omega

theorem ordinary (h : t≤m) (l : cell m (F c) s ≤ cell m i t) (b : cell m i t ≤ n+reach m d) :
    Normal m M v i t := by
  obtain ⟨j,jc,rfl⟩ := a.detach (after_slot l (h.trans (Nat.le_succ _)))
  rw [a.tail _ le_rfl,a.tail _ jc,cell_shift,cell_shift] at l
  rw [a.tail _ jc,cell_shift] at b
  have x := Nat.le_of_add_le_add_right l
  have y := Nat.le_of_add_le_add_right b
  obtain ⟨w,i,f,p⟩ := a.src.normal x h y
  rcases p.wire.levels.eq_or_lt with rfl|e
  · exact ⟨_,_,_,a.flat p x y⟩
  exact ⟨_,_,_,a.raised p e x y (fun _ b => a.drift.previous p e y b)⟩

theorem last (l : F c ≤ i) (b : peak m i≤n+reach m d) :
    Last m M v i (n+reach m d) := by
  obtain ⟨i,ci,rfl⟩ := a.detach l
  rw [a.peak_shift ci] at b
  have e := Nat.le_of_add_le_add_right b
  have old : cell m c s ≤ peak m i := cell_mono ci a.src.level
  have atp := a.src.block
  have one := a.src.high old e
  have two := a.src.slot e
  have p : 0<peak m i := (by decide : 0<2).trans (cell_pos ..)
  have q : cell m c s ≤ wall m (i+1) := old.trans (by rw [wall_peak];omega)
  have u1 : wall m (F i+1)=wall m (i+1)+reach m d := by
    rw [wall_peak,a.peak_shift ci,wall_peak];omega
  rcases a.src.path.final.profile.last i e with z|⟨w,j,f,b0,compat,b1⟩
  · left
    constructor
    · rw [a.peak_shift ci,a.row_high old]
      apply Exact.forward_thin atp one two
      rw [←a.src.actual p e]
      exact z.1
    intro l
    rw [u1] at l
    have r := Nat.le_of_add_le_add_right l
    rw [u1,a.row_high q]
    apply Exact.forward_thin atp (a.src.high q r) (a.src.slot r)
    rw [←a.src.actual (p.trans_le (by rw [wall_peak];omega)) r]
    exact z.2 r
  have w0 := b0.wire.terminal rfl
  refine .inr ⟨w,j,F ∘ f,a.raised b0 w0 old e (fun _ b => a.drift.previous b0 w0 e b),
    a.drift.through compat w0 ((Nat.le_succ (top m i)).trans e),?_⟩
  intro l
  rw [u1] at l
  have r := Nat.le_of_add_le_add_right l
  have low := a.src.high q r
  have hi := a.src.slot r
  have idx := a.src.actual ((by decide : 0<2).trans_le (wall_pos m (i+1))) r
  rw [u1,a.row_high q,a.prior_eq w0]
  obtain ⟨c1,c2⟩ := b1 r
  exact ⟨forward_count atp low hi (by rwa [←idx]),by
    rw [Exact.forward_pivot atp low hi,←idx,c2,a.src.quiet w0 ((b0.wire.vert w0).2.2 rfl)]⟩

theorem trail (b : top m 1 ≤ n+reach m d) :
    Trail m M (out k) v (n+reach m d) :=
  a.old.append a.src.block.out_std a.front a.target a.src.level b a.data
    (fun _ _ p l t => a.ordinary p l t) (fun _ p t => a.last p t)

#print axioms trail
end GapStudy.Station.Seam
