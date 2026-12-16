import GapNext.JBound

/-! A fair process over any finite initial width, using just one dynamic band.
The stability of names and the strict order adapt OneY/PairPTO/ThresholdStage,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. -/
namespace GapStudy.GapNext.Dynamic
open OneY.PairPTO OneY.PairPTO.Window.Relax
open OneY.PairPTO.Source (Request schedule fair Stage)
open Ordinal
variable {r m n i j k c u p q a t l : ℕ}


def initial (r : ℕ) : Stage 1 where
  width := r
  M := SpineOrder.seed
  valid := ⟨fun h => (SpineOrder.seed_clean r).good.2.1 h,by intro i j x y a b; omega⟩
  pos := id
  slot := id
  unique := fun _ _ h => h
  onto := fun {i} h => ⟨i,h,rfl⟩

noncomputable def stage (r : Nat) : Nat → Stage 1 :=
  Nat.rec (initial r) (fun t s => s.next (schedule t))

theorem stage_succ (r t : Nat) :
    stage r (t+1) = (stage r t).next (schedule t) := rfl

theorem stage_fire {a : Request} {t : Nat} (ha : schedule t = a)
    (h : (stage r t).Edge a.k a.p a.c a.u) :
    stage r (t+1) = (stage r t).fire a h := by
  rw [stage_succ, ha, Stage.next, dif_pos h]

theorem width_mono {s t : Nat} (h : s ≤ t) :
    (stage r s).width ≤ (stage r t).width := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [stage_succ]; exact Nat.le_trans ih (Stage.next_width _ _)

theorem before_iff {s t x y : Nat} (h : s ≤ t)
    (hx : x < (stage r s).width) (hy : y < (stage r s).width) :
    (stage r t).Before x y ↔ (stage r s).Before x y := by
  induction h with
  | refl => exact Iff.rfl
  | step h ih =>
    rw [stage_succ, Stage.next_before _ _ (Nat.lt_of_lt_of_le hx (width_mono h))
      (Nat.lt_of_lt_of_le hy (width_mono h)), ih]

theorem edge_iff {s t k p x y : Nat} (h : s ≤ t)
    (hp : p < (stage r s).width) (hx : x < (stage r s).width) (hy : y < (stage r s).width) :
    (stage r t).Edge k p x y ↔ (stage r s).Edge k p x y := by
  induction h with
  | refl => exact Iff.rfl
  | step h ih =>
    rw [stage_succ, Stage.next_edge _ _ (Nat.lt_of_lt_of_le hp (width_mono h))
      (Nat.lt_of_lt_of_le hx (width_mono h)) (Nat.lt_of_lt_of_le hy (width_mono h)), ih]

def Point (r : Nat) := { i : Nat // ∃ t, i < (stage r t).width }

namespace Point

def name (x : Point r) : Nat := x.val

theorem born (x : Point r) : ∃ t, x.name < (stage r t).width := x.property

theorem ext {x y : Point r} (h : x.name = y.name) : x = y := Subtype.ext h

def Alive (x : Point r) (t : Nat) : Prop := x.name < (stage r t).width

theorem Alive.mono {x : Point r} {s t : Nat} (h : x.Alive s) (hst : s ≤ t) :
    x.Alive t := Nat.lt_of_lt_of_le h (width_mono hst)

theorem born_by (f : Nat → Point r) (n : Nat) :
    ∃ t, ∀ i, i < n → (f i).Alive t := by
  induction n with
  | zero => exact ⟨0, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := (f n).born
    refine ⟨max s t, fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hl
    · subst i
      exact Alive.mono ht (Nat.le_max_right _ _)
    · exact (hs i hl).mono (Nat.le_max_left _ _)

end Point

def lt (x y : Point r) : Prop := ∃ t, (stage r t).Before x.name y.name

def rel (k : Nat) (p x y : Point r) : Prop := ∃ t, (stage r t).Edge k p.name x.name y.name

variable {x y z p : Point r} {t k : Nat}

theorem lt_at (hx : x.Alive t) (hy : y.Alive t) (h : lt x y) :
    (stage r t).Before x.name y.name := by
  obtain ⟨s,hs⟩ := h
  rcases Nat.le_total t s with le | le
  · exact (before_iff le hx hy).mp hs
  · exact (before_iff le hs.1 hs.2.1).mpr hs

theorem rel_at (hp : p.Alive t) (hx : x.Alive t) (hy : y.Alive t) (h : rel k p x y) :
    (stage r t).Edge k p.name x.name y.name := by
  obtain ⟨s,hs⟩ := h
  rcases Nat.le_total t s with le | le
  · exact (edge_iff le hp hx hy).mp hs
  · exact (edge_iff le hs.2.1 hs.2.2.1.1 hs.2.2.1.2.1).mpr hs

theorem lt_irrefl (x : Point r) : ¬lt x x := by
  rintro ⟨_,h⟩
  exact Nat.lt_irrefl _ h.2.2

theorem lt_trans (h : lt x y) (g : lt y z) : lt x z := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  have a := (before_iff (Nat.le_max_left s t) hs.1 hs.2.1).mpr hs
  have b := (before_iff (Nat.le_max_right s t) ht.1 ht.2.1).mpr ht
  exact ⟨max s t,a.1,b.2.1,Nat.lt_trans a.2.2 b.2.2⟩

theorem lt_total (x y : Point r) : lt x y ∨ x = y ∨ lt y x := by
  obtain ⟨s,hs⟩ := x.born
  obtain ⟨t,ht⟩ := y.born
  have a := Nat.lt_of_lt_of_le hs (width_mono (Nat.le_max_left s t))
  have b := Nat.lt_of_lt_of_le ht (width_mono (Nat.le_max_right s t))
  rcases Nat.lt_trichotomy ((stage r (max s t)).pos x.name)
      ((stage r (max s t)).pos y.name) with h | h | h
  · exact .inl ⟨_,a,b,h⟩
  · exact .inr (.inl (Point.ext ((stage r (max s t)).unique a b h)))
  · exact .inr (.inr ⟨_,b,a,h⟩)

theorem rel_shape (h : rel k p x y) : k < 1 ∧ (p = x ∨ lt p x) ∧ lt x y := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨hk,hp,hxy,hpay⟩ := hs
  refine ⟨hk, ?_, s, hxy⟩
  have hb := ((stage r s).valid.layer hk).bound hxy.2.2 ((stage r s).slot hxy.2.1)
  rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ (Nat.le_trans hpay hb)) with e | l
  · exact .inl (Point.ext ((stage r s).unique hp hxy.1 e))
  · exact .inr ⟨s,hp,hxy.1,l⟩

theorem rel_weaken {q : Point r} (h : lt q p) (g : rel k p x y) : rel k q x y := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  have a := (before_iff (Nat.le_max_left s t) hs.1 hs.2.1).mpr hs
  have b := (edge_iff (Nat.le_max_right s t) ht.2.1 ht.2.2.1.1 ht.2.2.1.2.1).mpr ht
  exact ⟨max s t,b.1,a.1,b.2.2.1,Nat.le_trans (Nat.succ_le_succ (Nat.le_of_lt a.2.2))
    b.2.2.2⟩


def original (i : ℕ) (l : i < r) : Point r := ⟨i,0,l⟩

theorem initial_lt (x y : ℕ) (l : x < y) (k : y < r) :
    lt (original x (l.trans k)) (original y k) := ⟨0,l.trans k,k,l⟩

theorem initial_edge (i j l : ℕ) (a : i < j) (b : j < l) (h : l < r) :
    rel 0 (original i (a.trans (b.trans h))) (original j (b.trans h)) (original l h) := by
  refine ⟨0,Nat.succ_pos _,a.trans (b.trans h),⟨b.trans h,h,b⟩,?_⟩
  change i+1 ≤ SpineOrder.seed 0 j l
  simp [SpineOrder.seed,b.ne,a]

#print axioms initial_edge
end GapStudy.GapNext.Dynamic

