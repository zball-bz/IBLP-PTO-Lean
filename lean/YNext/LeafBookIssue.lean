import YNext.LeafBookBridge

namespace YNext.TreeBook.Table.Ledger
open OmegaY
open OmegaY.PTO (Table Word Price old old_lt old_ge old_strict old_cut Stem stem_bump bump_degree bump_coeff_same)
open OmegaY.PTO.Table hiding Ledger Start InBand ticket_complete
open Row (bump)
open scoped Classical
noncomputable section
variable {F G : Frame} {K r n k i x y z a c u v L : ℕ} {M : Table K} {j l b : Fin K}
  {s t H : Word K} {D : Ledger F r n M} {E : Ledger G r n M}

namespace Foreign
variable (q : D.Foreign k c H j) (pay : Payment r n M c u k H)
    (d₀ : D.Disciplined) {U : Row} {p : ℕ}
    (step : Stroke F G K (D.T k j (Word.head j H) c).val p U)
    (band : InBand K r U)
local notation "T₀" => D.T k j (Word.head j H) c
local notation "W" => step.change
local notation "E₀" => d₀.push W


include q pay d₀ in
theorem prefix_lt (nf : F.Normal) (e : b<j) : D.T k b (Word.head b H) c<T₀ :=
  before nf d₀.nest d₀.labels pay.kr e (D.ticket pay.kr (pay.prefix_ticket _))
    (D.ticket pay.kr (pay.prefix_ticket _)) (q.last.1.2 _ e)

include q pay in
theorem prefix_row (bj : b<j) : (E₀).row k H c b=D.row k H c b :=
  (W).report_fixed (x:=D.T k b (Word.head b H) c)
    (step.stationary (q.prefix_lt pay d₀ step.align.orig.full bj)) _ _

include q pay in
theorem prefix_stem : Stem (degree j) (D.row k H c j) ((E₀).row k H c j) := by
  have src := D.live_exact pay.kr pay.cu pay.un pay.pay
  have tgt := (E₀).live_exact pay.kr pay.cu pay.un pay.pay
  have a := shared_prefix (j:=j) src tgt pay.kr
    (fun b bj => (q.prefix_row pay d₀ step bj).symm) le_rfl le_rfl
  exact (stem_bump _ _).symm.trans (a.trans (stem_bump _ _))

include q pay in
theorem anchor (bj : b<j) :
    Covers G (degree b) ((E₀).row k H c b) ((E₀).T k b (Word.head b H) c) (step.left T₀) := by
  have l := q.prefix_lt pay d₀ step.align.orig.full bj
  have g := d₀.nest pay.kr bj (D.ticket pay.kr (pay.prefix_ticket _))
    (D.ticket pay.kr (pay.prefix_ticket _))
  change Covers G _ _ (step.change.col (D.T k b (Word.head b H) c)) _
  rw [q.prefix_row pay d₀ step bj,step.old_left l]
  exact step.left_cover g step.cu

include pay band in
theorem paid :
    Saturates G (degree j) (D.row k H c j) (step.left T₀) (step.change.col T₀) := by
  have g := D.live_exact pay.kr pay.cu pay.un pay.pay
  have low : D.beta k H c j<U := by
    apply Row.lt_iff.mpr
    refine ⟨K,fun m km => (D.beta_stem pay.kr g j m km).trans (band.2 m km).symm,?_⟩
    rw [D.beta_band pay.kr g j,band.1]
    exact Nat.succ_lt_succ pay.kr
  have p := step.left_peak (D.full pay.kr (g j)).peak step.cu
  change Peak G (degree j) (step.left T₀) (D.row k H c j) at p
  have t : U<F.limit :=
    step.align.orig.bounded step.align.uw (step.align.orig.shape step.align.edge).2.2.2
  rw [step.root _ rfl]
  refine ⟨p,step.target.full,p.occurs.ready step.target.full,
    (low.trans t).trans_eq step.limit.symm,?_⟩
  intro z e l
  have v := l.trans low
  change z∈G.leaves (T₀).val at e
  rw [step.left_leaf _ step.cu] at e
  exact step.cross_root step.cu (step.align.orig.lower step.align.edge e v.le) v

theorem below_head {x : Fin F.width} (h : x<T₀) : (W).col x<step.left T₀ := by
  rw [step.old_left h];exact h

theorem fresh (x : Fin F.width) : step.left T₀≠(W).col x := by
  rcases lt_or_ge x (T₀) with h|h
  · exact (below_head step h).ne'
  exact (show step.left T₀<(W).col x from step.cu.trans_le (step.new_roots h)).ne

include q pay band in
def invoice : (E₀).Receipt k c u H j where
  normal := step.target.full
  clean := (d₀.moved W).toClean
  pay := pay
  prior := d₀.preserved W q
  head := step.left T₀
  row := D.row k H c j
  lower := below_head step (q.label_lt pay d₀.toClean)
  new := fun y _ => fresh step (D.C y)
  inside := by
    intro i b s x ir a t
    apply below_head step
    exact (old_strict _ _).lt_iff_lt.mp
      (by rw [←step.right_index,←step.right_index];exact t)
  stem := q.prefix_stem pay d₀ step
  paid := paid pay step band

theorem anchored : (invoice q pay d₀ step band).Anchored :=
  fun _ b => anchor q pay d₀ step b

end Foreign
#print axioms Foreign.invoice
#print axioms Foreign.anchored
end
end YNext.TreeBook.Table.Ledger
