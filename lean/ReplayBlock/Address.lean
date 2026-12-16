import ReplayBlock.Layout

namespace GapStudy.Station.Layout
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Tower (Warp)
variable {m i j n s u v x y : ℕ} {B E : Book} (D : Layout m)

theorem offset_le (i : ℕ) : D.reindex i ≤ i+D.delay := by
  rcases le_or_gt D.col i with h|h
  · exact (D.tail i h).le
  have t := D.tail _ le_rfl
  have g := D.reindex.strict
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h.le
  have a : D.reindex i+k ≤ D.reindex (i+k) := by
    clear e
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans_lt (g (Nat.lt_succ_self _))
  rw [←e] at a
  omega

theorem top_fit (h : top m i ≤ (B D.base).stop) :
    top m (D.reindex i) ≤ (D.startPage B).stop := by
  rw [D.start_stop]
  exact (top_mono (D.offset_le i)).trans (by rw [top,cell_shift];exact Nat.add_le_add_right h _)

theorem start_agree (l : ∀ t, t≤top m i → (B D.base).atN t=(E D.base).atN t)
    (a : x≤top m (D.reindex i)) :
    (D.startPage B).atN x=(D.startPage E).atN x ∧
    (D.startPage B).row x=(D.startPage E).row x := by
  have b := a.trans (top_mono (D.offset_le i))
  rw [show top m (i+D.delay) = top m i+reach m D.delay from cell_shift ..] at b
  simp only [startPage,glued,Function.update_self,stitch,Function.comp_apply,
    l (x-reach m D.delay) (by omega),and_self]

theorem front_base (h : Front B E D.base (top m i))
    (b : top m i ≤ (B D.base).stop) (e : top m i ≤ (E D.base).stop) :
    Front (D.dest B) (D.dest E) D.land (top m (D.reindex i)) := by
  refine ⟨fun t l => (D.dest_prior _ l).trans (D.dest_prior _ l).symm,?_,?_⟩
  · intro x p
    rw [D.dest_base,D.dest_base,Page.at_trim _ (p.trans (D.top_fit b)),
      Page.at_trim _ (p.trans (D.top_fit e))]
    exact (D.start_agree h.addr p).1
  intro x p
  rw [D.dest_base,D.dest_base,Page.row_trim _ (p.trans (D.top_fit b)),
    Page.row_trim _ (p.trans (D.top_fit e))]
  exact (D.start_agree h.addr p).2

theorem later_fit (k : Block) {A : Page} (p : top m i≤A.stop) :
    top m (rates m k A i) ≤ (afterPage m k A).stop := by
  rw [after_stop,←span_top]
  exact scaled_stop p _ _

theorem front_later (a : D.base<u) (h : Front B E u (top m i))
    (b : top m i ≤ (B u).stop) (e : top m i ≤ (E u).stop) :
    Front (D.dest B) (D.dest E) (D.level u) (top m (rates m D.block (B u) i)) := by
  have t := rates_agree (k:=D.block) h.addr i le_rfl
  have g := later_fit D.block e
  rw [←t] at g
  refine ⟨fun _ v => D.full_front h.old v,?_,?_⟩
  · intro x p
    rw [D.dest_new B a,D.dest_new E a,Page.at_trim _ (p.trans (later_fit D.block b)),
      Page.at_trim _ (p.trans g)]
    exact (after_agree h.addr _ x p).1
  intro x p
  rw [D.dest_new B a,D.dest_new E a,Page.row_trim _ (p.trans (later_fit D.block b)),
    Page.row_trim _ (p.trans g)]
  exact (after_agree h.addr _ x p).2

theorem image_key (p : ∀ s, s<D.base → B s=D.caller s)
    (l : top m i ≤ (B u).stop) :
    D.image (key m B u i)=key m (D.dest B) (D.level u) (D.cols B u i) := by
  let E := B.limit u (top m i)
  have h : Front B E u (top m i) := Front.taken _ _ _
  have e : top m i≤(E u).stop := by unfold E;rw [Book.at_end];exact le_rfl
  rcases lt_trichotomy u D.base with y|rfl|y
  · rw [image,key_level,if_pos y,D.fixed y,D.cols_old _ y,plain_apply]
    exact Front.stamp ⟨fun _ v => (D.fixed_page p (v.trans y)).symm,
      fun _ _ => by rw [D.fixed_page p y],fun _ _ => by rw [D.fixed_page p y]⟩
  · rw [image,key_level,key_col,if_neg (Nat.lt_irrefl _),D.now,D.cols_base,D.cols_base]
    exact (D.front_base h l e).stamp.symm
  rw [image,key_level,key_col,if_neg y.not_gt,D.cols_new _ y,D.cols_new _ y]
  change key m (D.dest E) _ (rates m D.block (E u) i)=_
  rw [←rates_agree (k:=D.block) h.addr i le_rfl]
  exact (D.front_later y h l e).stamp.symm

end GapStudy.Station.Layout
