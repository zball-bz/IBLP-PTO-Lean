import Carry.Minimum
import OneYTruth.PairPTO.Exact

/-! Each window has a least order type. An equivalent condition for
the comparison with a Y seed involves only finite tables and ranks. -/
namespace OneY.PairPTO.Window
open Ordinal
variable {r H k t x : ℕ}

def orig (r H a : ℕ) : Point r H := if h : a<H+2 then
  ⟨a,0,h⟩ else right r H

theorem orig_at (r H : ℕ) {i} (l : i<H+2) : (orig r H i).name = i := by
  unfold orig;erw [dif_pos l];rfl

theorem free_of_pins (f : ℕ → Point r H) {c u : ℕ} (a : H≤c) (b : c<u)
    (pins : ∀ i, i<H → f i=orig r H i)
    (ordered : ∀ i j, i<j → j≤u → lt (f i) (f j)) : Free (f c) := by
  by_contra h
  have low : (f c).name < H := lt_of_not_ge h
  have p := ordered (f c).name c (by omega) b.le
  have q : f (f c).name=f c := by
    rw [pins _ low];exact Point.ext (orig_at r H (by omega))
  rw [q] at p
  exact lt_irrefl _ p

noncomputable def model (r H : ℕ) : Model r H (Point r H) lt where
  edge := Use
  init := orig r H
  start := by
    intro a b ab h
    refine ⟨0,?_⟩
    rw [orig_at r H (ab.trans h),orig_at r H h]
    exact ⟨ab.trans h,h,ab⟩
  base := by
    intro i p k l
    refine ⟨⟨0,?_⟩,?_,?_⟩
    · rw [orig_at _ _ (show p<H+2 by omega),orig_at _ _ (show H<H+2 by omega),
        orig_at _ _ (show H+1<H+2 by omega)]
      exact ⟨k.1,show p<H+2 by omega,⟨show H<H+2 by omega,Nat.lt_succ_self H.succ,
        Nat.lt_succ_self H⟩,Nat.succ_le_succ l⟩
    · unfold Free;rw [orig_at _ _ (by omega)]
    exact k.2.imp_right (fun h => by unfold Anchor;rw [orig_at _ _ (by omega)];exact h)
  trans := lt_trans
  less l e := e.weaker l
  steps a b := a.trans b
  answer := by
    classical
    intro f c u k t gate cu pins inc _ tc ed
    let s := (Finset.range u).image f
    have mem (a) (l : a<u) : f a ∈ s :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr l)
    have lower (x) (m : x∈s) : lt x (f u) := by
      obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp m
      exact inc _ _ (Finset.mem_range.mp h) le_rfl
    obtain ⟨g,sm,low,fix,_,inside,ends⟩ := reflect s (mem _ cu) lower ed
    refine ⟨g ∘ f,fun a b ab l => sm _ (mem _ (ab.trans l)) _ (mem _ l)
      (inc _ _ ab l.le),fun a l => low _ (mem _ l),
      fun a l => fix _ (mem _ (l.trans cu)) (inc _ _ l cu.le),?_,?_⟩
    · intro i p x y _ _ px xy yu e
      exact inside i _ _ _ (mem _ (by omega)) (mem _ (xy.trans yu)) (mem _ yu) e
    intro i p x _ _ px xu req e
    exact ends i _ _ (mem _ (by omega)) (mem _ xu)
      (req.imp_right fun w => ⟨w.1,inc _ _ w.2 (by omega)⟩) e

def types (r H : ℕ) : Set Ordinal.{0} :=
  {o | ∃ (X : Type) (L : X → X → Prop) (w : IsWellOrder X L),
       Nonempty (Model r H X L) ∧ @Ordinal.type _ L w = o}

theorem least (r H : ℕ) : IsLeast (types r H) (orderType r H) := by
  refine ⟨⟨Point r H,lt,ordered r H,⟨model r H⟩,rfl⟩,?_⟩
  rintro a ⟨X,L,w,⟨A⟩,rfl⟩
  letI := w
  exact A.minimal

#print axioms least
end OneY.PairPTO.Window
