import YNext.Bounds

/-! Clip a complete display at the actual direct parent selected by
the numeric bad root. Only the last column is truncated. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}


theorem Sheet.crop (a : Sheet X P F b n w) (pre : Y <+: X)
    (nm : m≤n) {v : ℕ→ℕ} (short : ∀ j, j<m → v j≤w j)
    (fit : ∀ j, j<m → F j (v j) ≤ Y.length)
    (high_order : ∀ i j t, j<m → P.high t j=some i → P.height i≤P.height j) :
    Sheet Y P F b m v := by
  have stay {j i : ℕ} (u : j<m) (l : i≤v j) (p : 0< i) :
      line Y (F j i)=line X (F j i) := by
    have q := a.col (u.trans_le nm)
    exact (lineInitial pre ((q.le l (short _ u)).trans (fit _ u))
      (q.pos p (l.trans (short _ u)))).symm
  refine ⟨⟨?_,fun h => fit _ h,?_⟩,?_,?_,?_⟩
  · intro j l;exact ((a.col (l.trans_le nm)).slice (short _ l)).trim pre (fit _ l)
  · intro i j l h
    exact ((a.col ((l.trans h).trans_le nm)).le (short _ (l.trans h)) le_rfl).trans_lt
      (a.sep l (h.trans_le nm))
  · intro j i h q p
    exact (a.clear (h.trans_le nm) (q.trans (short _ h)) p).change (stay h q p.1)
  · intro i j t h q e
    obtain ⟨left,right⟩ := a.low (h.trans_le nm) (q.trans (short _ h)) e
    exact ⟨left.change (stay h (by rw [B_step] at q;omega) (Nat.succ_pos _)),
      right.change (stay h q (B_pos _))⟩
  intro i j t h l q e
  exact (a.high (h.trans_le nm) l (q.trans (short _ h)) e).change
    (high_order _ _ _ h e) (stay h q (by unfold H;omega))

namespace Plan
variable {p : Plan}

structure Input (p : Plan) (X : Diagram) (F : ℕ→ℕ→ℕ) : Prop where
  valid : Path D X
  sheet : Sheet X p.old F p.cap (p.last+1) p.stop
  endAt : X.length=F p.last (p.point p.top)
  tail : F p.last (p.stop p.last)<X.length
  main : Face (active X) (F p.src) (F p.last ∘ p.through) (p.point p.floor)

variable (p)
theorem payment (s : Full Y p.old F p.cap (p.last+1)) :
    Face (line Y (F p.last (p.point p.top))) (F p.src) (F p.last ∘ p.through)
      (p.point p.floor) := by
  cases e : p.upper with
  | false =>
    have l : p.slot≤p.old.height p.last := (p.small_pay e).2.le
    have v := (s.low (Nat.lt_succ_self _) (bound_low l) (p.lowPay e)).1
    simp only [point,through,e,Bool.false_eq_true,if_false,Function.comp_id]
    exact v
  | true =>
    have v := s.high (Nat.lt_succ_self _) (p.room e) (bound_high (p.room e).le) (p.topPay e)
    unfold Upper Vertical at v
    rw [Function.comp_apply,skip_top (m:=p.old.height p.Q.y+1) (n:=p.old.height p.last+1)
      (Nat.succ_le_succ (p.big_pay e).2.le)] at v
    simp only [point,through,e,if_true]
    exact v

theorem clip (s : Full Y p.old F p.cap (p.last+1)) (valid : Path D Y) :
    ∃ X, X <+: Y ∧ Input p X F := by
  let n := F p.last (p.point p.top)
  let X := Y.take n
  have q := s.col (Nat.lt_succ_self p.last)
  have sub : X <+: Y := List.take_prefix _ _
  have e : X.length=n := by
    have u : n≤Y.length := s.below (Nat.lt_succ_self _) (Nat.le_of_succ_le p.slot_right)
    rw [show X=Y.take n by rfl,List.length_take,min_eq_left u]
  have pos := q.pos (p.point_pos p.top) (Nat.le_of_succ_le p.slot_right)
  have last : F p.last (p.stop p.last)<X.length := by
    rw [e,p.stop_last]
    exact q.strict (by have := p.point_pos p.top;omega) (Nat.le_of_succ_le p.slot_right)
  refine ⟨X,sub,valid.trans (Path.ofPrefix sub),?_,e,last,?_⟩
  · apply s.crop sub le_rfl (fun j _ => p.stop_le j)
    · intro j l
      rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|h
      · exact last.le
      rw [e]
      exact (s.ord h (Nat.lt_succ_self _) (p.stop_le j) (Nat.le_of_succ_le p.slot_right)).le
    exact fun _ _ _ _ a => (p.support a).2.le
  rw [←activeLine,←lineInitial sub le_rfl (by omega),e]
  exact p.payment s

theorem term : p.last<p.last+1 := Nat.lt_succ_self _
theorem root : p.src<p.last+1 := p.sl.trans (Nat.lt_succ_self _)
variable {p}
namespace Input
variable (a : Input p X F)
include a

theorem pivot : (active X).pivot = F p.src (p.point p.floor) := a.main.pivot
theorem start : (active X).minPt=F p.src 0 := a.main.left
theorem positive : 0<(active X).pivot := by
  rw [a.pivot]
  exact (a.sheet.col p.root).pos (p.point_pos _) (Nat.le_of_succ_le p.root_size)

theorem live (l : j≤p.last) (r : i≤p.stop j) : F j i<X.length := by
  rcases l.eq_or_lt with rfl|q
  · exact ((a.sheet.col p.term).le r le_rfl).trans_lt a.tail
  exact (a.sheet.ord q p.term r le_rfl).trans a.tail

theorem stage (b : ℕ) : AtBlock (Block.mk X b) := AtBlock.all a.valid a.positive b
theorem prev (l : j<p.src) (r : i≤p.stop j) : F j i<(active X).minPt := by
  rw [a.start]
  exact ((a.sheet.col (l.trans p.root)).le r le_rfl).trans_lt (a.sheet.sep l p.root)

theorem after (l : p.src<j) (u : j≤p.last) (r : i≤p.stop j) :
    (active X).pivot < F j i := by
  rw [a.pivot]
  exact a.sheet.ord l (Nat.lt_succ_of_le u) (Nat.le_of_succ_le p.root_size) r

theorem keep (l : j<p.src) (r : i≤p.stop j) (b : ℕ) :
    site X b (F j i)=F j i := (a.stage 0).siteOld (a.prev l r) _

theorem pay (i : ℕ) (l : i<p.point p.floor) (b : ℕ) :
    site X (b+1) (F p.src i)=site X b (F p.last (p.through i)) := by
  have h := a.stage b
  have d := a.main.cell i l
  have z : (active X).minPt≤F p.src i := by
    rw [a.start]
    exact (a.sheet.col p.root).le (Nat.zero_le _) (by have := p.root_size;omega)
  have v : F p.src i <(active X).pivot := by
    rw [a.pivot]
    exact (a.sheet.col p.root).strict l (Nat.le_of_succ_le p.root_size)
  have e : shiftPt X (F p.src i)=F p.last (p.through i) := d.mate h.ctrl
  rw [h.siteMid z v (List.mem_of_mem_take (d.left h.ctrl)),e]

end Input
end Plan
end YNext.Band
