import YNext.Seams

/-! A real 1-Y parent chooses the physical control without a search
through intermediate preparation scripts. -/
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


structure Input (p : Deal) (X : Diagram) (F : Grid) : Prop where
  valid : Path IBLP.D X
  sheet : Draw X p.old F p.depth p.cap (p.last+1) p.limit
  endAt : X.length=F p.last (p.point (p.srcShape p.last))
  tail : F p.last (p.limit p.last)<X.length
  main : Face (active X) (F p.src) (F p.last ∘ p.pair) (p.point (p.srcShape p.src))

theorem term : p.last<p.last+1 := Nat.lt_succ_self _
theorem root : p.src<p.last+1 := p.sl.trans p.term

theorem payment (s : Full X p.old F p.depth p.cap (p.last+1)) :
    Face (line X (F p.last (p.point (p.srcShape p.last)))) (F p.src) (F p.last ∘ p.pair)
      (p.point (p.srcShape p.src)) := by
  have u : beta (p.srcShape p.last) p.layer p.slot≤stop p.old p.depth p.cap p.last :=
    Nat.le_of_succ_le (beta_fit p.legal p.both.2)
  have w : Arrow X (F p.src) (F p.last) (p.srcShape p.src) (p.srcShape p.last) p.layer (A p.slot) :=
    (s.read p.legal p.term u p.seed).1
  unfold Arrow Vertical at w
  rw [Function.comp_apply,p.through.after] at w
  exact w

theorem clip (s : Full Y p.old F p.depth p.cap (p.last+1)) (valid : Path IBLP.D Y) :
    ∃ X, X <+: Y ∧ Input p X F := by
  let n := F p.last (p.point (p.srcShape p.last))
  let X := Y.take n
  have q := s.col p.term
  have sub : X <+: Y := List.take_prefix _ _
  have b := Nat.le_of_succ_le (p.point_fit p.both.2)
  have e : X.length=n := by
    have u : n≤Y.length := s.below p.term b
    rw [show X=Y.take n by rfl,List.length_take,min_eq_left u]
  have pos := q.pos (p.point_pos _) b
  have l : F p.last (p.limit p.last)<X.length := by
    rw [e,p.last_old]
    exact q.strict (Nat.sub_lt (p.point_pos _) (by decide)) b
  refine ⟨X,sub,valid.trans (Path.ofPrefix sub),?_,e,l,?_⟩
  · apply s.crop p.good sub le_rfl (fun j _ => p.short j)
    intro j h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|v
    · exact l.le
    rw [e]
    exact (s.ord v p.term (p.short j) b).le
  rw [←activeLine,←lineInitial sub le_rfl (by omega),e]
  exact p.payment s

variable {p}
namespace Input
variable (a : Input p X F)
include a

theorem pivot : (active X).pivot=F p.src (p.point (p.srcShape p.src)) := a.main.pivot
theorem start : (active X).minPt=F p.src 0 := a.main.left
theorem positive : 0<(active X).pivot := by
  rw [a.pivot]
  exact (a.sheet.col p.root).pos (p.point_pos _) (Nat.le_of_succ_le p.guide)

theorem live (l : j≤p.last) (r : i≤p.limit j) : F j i<X.length := by
  rcases l.eq_or_lt with rfl|q
  · exact ((a.sheet.col p.term).le r le_rfl).trans_lt a.tail
  exact (a.sheet.ord q p.term r le_rfl).trans a.tail

theorem stage (b : ℕ) : AtBlock (Block.mk X b) := AtBlock.all a.valid a.positive b

theorem early (l : j<p.src) (r : i≤p.limit j) : F j i<(active X).minPt := by
  rw [a.start]
  exact ((a.sheet.col (l.trans p.root)).le r le_rfl).trans_lt (a.sheet.sep l p.root)

theorem after (l : p.src<j) (u : j≤p.last) (r : i≤p.limit j) :
    (active X).pivot<F j i := by
  rw [a.pivot]
  exact a.sheet.ord l (Nat.lt_succ_of_le u) (Nat.le_of_succ_le p.guide) r

theorem keep (l : j<p.src) (r : i≤p.limit j) (b : ℕ) :
    site X b (F j i)=F j i := (a.stage 0).siteOld (a.early l r) _

theorem pay (i : ℕ) (l : i<p.point (p.srcShape p.src)) (b : ℕ) :
    site X (b+1) (F p.src i)=site X b (F p.last (p.pair i)) := by
  have h := a.stage b
  have w := a.main.cell i l
  have z : (active X).minPt≤F p.src i := by
    rw [a.start]
    exact (a.sheet.col p.root).le (Nat.zero_le _) (by have := p.guide;omega)
  have v : F p.src i<(active X).pivot := by
    rw [a.pivot]
    exact (a.sheet.col p.root).strict l (Nat.le_of_succ_le p.guide)
  have e : shiftPt X (F p.src i)=F p.last (p.pair i) := w.mate h.ctrl
  rw [h.siteMid z v (List.mem_of_mem_take (w.left h.ctrl)),e]

theorem base_le (l : j≤p.last) : F 0 0≤F j 0 := by
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · exact le_rfl
  exact (a.sheet.ord pos (Nat.lt_succ_of_le l) (Nat.zero_le _) (Nat.zero_le _)).le

theorem base : Draw (expand X 0) p.old F p.depth p.cap (p.last+1) p.limit := by
  rw [expand_zero]
  refine a.sheet.crop p.good (List.dropLast_prefix _) le_rfl (fun _ _ => le_rfl) ?_
  intro j l
  rw [List.length_dropLast]
  have := a.live (Nat.le_of_lt_succ l) (i:=p.limit j) le_rfl
  omega

end Input
end Deal
end YNext.Tower
