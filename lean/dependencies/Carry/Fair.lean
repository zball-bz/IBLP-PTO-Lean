import GapBridge.MixedLedger

/-!
A fair schedule with H fixed anchors and r moving levels.
Uses ThresholdStage (and adapts its persistence and limit lemmas) from
Phyrion1343/WO-PTO-Lean e198ad45ffc3c8cc697eee354471cd58da20998b
under the Apache License 2.0. Requests outside the window are ignored.
-/
namespace OneY.PairPTO.Window
open Source

def seed (r H : Nat) : Stage (r+1) where
  width := H+2
  M := Prices.full
  valid := Prices.full_valid _ _
  pos := id
  slot := id
  unique := fun _ _ h => h
  onto := fun {i} h => ⟨i,h,rfl⟩

variable {r H : Nat}

def request (H : Nat) (s : Stage (r+1)) (a : Request) : Request :=
  if H ≤ s.pos a.c ∧ (a.k < r ∨ s.pos a.p < H) then a else ⟨r+1,0,0,0⟩

def stage (r H : Nat) : Nat → Stage (r+1)
  | 0 => seed r H
  | t+1 => (stage r H t).next (request H (stage r H t) (schedule t))

def active (r H t : Nat) := request H (stage r H t) (schedule t)

theorem stage_succ (r H t : Nat) :
    stage r H (t+1) = (stage r H t).next (active r H t) := by rw [stage]; rfl

theorem permitted {a : Request} {t : Nat} (e : active r H t = a)
    (h : (stage r H t).Edge a.k a.p a.c a.u) :
    H ≤ (stage r H t).pos a.c ∧ (a.k < r ∨ (stage r H t).pos a.p < H) := by
  unfold active request at e
  split at e
  · subst a; assumption
  · subst a
    exact False.elim (Nat.lt_irrefl _ h.1)

theorem stage_fire {a : Request} {t : Nat} (e : active r H t = a)
    (h : (stage r H t).Edge a.k a.p a.c a.u) :
    stage r H (t+1) = (stage r H t).fire a h := by
  rw [stage_succ,e,Stage.next,dif_pos h]

theorem width_mono {s t : Nat} (h : s ≤ t) :
    (stage r H s).width ≤ (stage r H t).width := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [stage_succ]; exact Nat.le_trans ih (Stage.next_width _ _)

theorem before_iff {s t x y : Nat} (h : s ≤ t)
    (hx : x < (stage r H s).width) (hy : y < (stage r H s).width) :
    (stage r H t).Before x y ↔ (stage r H s).Before x y := by
  induction h with
  | refl => exact Iff.rfl
  | step h ih =>
    rw [stage_succ, Stage.next_before _ _ (Nat.lt_of_lt_of_le hx (width_mono h))
      (Nat.lt_of_lt_of_le hy (width_mono h)), ih]

theorem edge_iff {s t k p x y : Nat} (h : s ≤ t)
    (hp : p < (stage r H s).width) (hx : x < (stage r H s).width) (hy : y < (stage r H s).width) :
    (stage r H t).Edge k p x y ↔ (stage r H s).Edge k p x y := by
  induction h with
  | refl => exact Iff.rfl
  | step h ih =>
    rw [stage_succ, Stage.next_edge _ _ (Nat.lt_of_lt_of_le hp (width_mono h))
      (Nat.lt_of_lt_of_le hx (width_mono h)) (Nat.lt_of_lt_of_le hy (width_mono h)), ih]

def Point (r H : Nat) := { i : Nat // ∃ t, i < (stage r H t).width }

namespace Point

def name (x : Point r H) : Nat := x.val

theorem born (x : Point r H) : ∃ t, x.name < (stage r H t).width := x.property

theorem ext {x y : Point r H} (h : x.name = y.name) : x = y := Subtype.ext h

def Alive (x : Point r H) (t : Nat) : Prop := x.name < (stage r H t).width

theorem Alive.mono {x : Point r H} {s t : Nat} (h : x.Alive s) (hst : s ≤ t) :
    x.Alive t := Nat.lt_of_lt_of_le h (width_mono hst)

theorem born_by (f : Nat → Point r H) (n : Nat) :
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

def lt (x y : Point r H) : Prop := ∃ t, (stage r H t).Before x.name y.name

def rel (k : Nat) (p x y : Point r H) : Prop := ∃ t, (stage r H t).Edge k p.name x.name y.name

variable {x y z p : Point r H} {t k : Nat}

theorem lt_at (hx : x.Alive t) (hy : y.Alive t) (h : lt x y) :
    (stage r H t).Before x.name y.name := by
  obtain ⟨s,hs⟩ := h
  rcases Nat.le_total t s with le | le
  · exact (before_iff le hx hy).mp hs
  · exact (before_iff le hs.1 hs.2.1).mpr hs

theorem rel_at (hp : p.Alive t) (hx : x.Alive t) (hy : y.Alive t) (h : rel k p x y) :
    (stage r H t).Edge k p.name x.name y.name := by
  obtain ⟨s,hs⟩ := h
  rcases Nat.le_total t s with le | le
  · exact (edge_iff le hp hx hy).mp hs
  · exact (edge_iff le hs.2.1 hs.2.2.1.1 hs.2.2.1.2.1).mpr hs

theorem lt_irrefl (x : Point r H) : ¬lt x x := by
  rintro ⟨_,h⟩
  exact Nat.lt_irrefl _ h.2.2

theorem lt_trans (h : lt x y) (g : lt y z) : lt x z := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  have a := (before_iff (Nat.le_max_left s t) hs.1 hs.2.1).mpr hs
  have b := (before_iff (Nat.le_max_right s t) ht.1 ht.2.1).mpr ht
  exact ⟨max s t,a.1,b.2.1,Nat.lt_trans a.2.2 b.2.2⟩

theorem lt_total (x y : Point r H) : lt x y ∨ x = y ∨ lt y x := by
  obtain ⟨s,hs⟩ := x.born
  obtain ⟨t,ht⟩ := y.born
  have a := Nat.lt_of_lt_of_le hs (width_mono (Nat.le_max_left s t))
  have b := Nat.lt_of_lt_of_le ht (width_mono (Nat.le_max_right s t))
  rcases Nat.lt_trichotomy ((stage r H (max s t)).pos x.name)
      ((stage r H (max s t)).pos y.name) with h | h | h
  · exact .inl ⟨_,a,b,h⟩
  · exact .inr (.inl (Point.ext ((stage r H (max s t)).unique a b h)))
  · exact .inr (.inr ⟨_,b,a,h⟩)

theorem rel_shape (h : rel k p x y) : k < r+1 ∧ (p = x ∨ lt p x) ∧ lt x y := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨hk,hp,hxy,hpay⟩ := hs
  refine ⟨hk, ?_, s, hxy⟩
  have hb := ((stage r H s).valid.layer hk).bound hxy.2.2 ((stage r H s).slot hxy.2.1)
  rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ (Nat.le_trans hpay hb)) with e | l
  · exact .inl (Point.ext ((stage r H s).unique hp hxy.1 e))
  · exact .inr ⟨s,hp,hxy.1,l⟩

theorem rel_weaken {q : Point r H} (h : lt q p) (g : rel k p x y) : rel k q x y := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  have a := (before_iff (Nat.le_max_left s t) hs.1 hs.2.1).mpr hs
  have b := (edge_iff (Nat.le_max_right s t) ht.2.1 ht.2.2.1.1 ht.2.2.1.2.1).mpr ht
  exact ⟨max s t,b.1,a.1,b.2.2.1,Nat.le_trans (Nat.succ_le_succ (Nat.le_of_lt a.2.2))
    b.2.2.2⟩

def left (r H : Nat) : Point r H := ⟨H,0,by change H < H+2; omega⟩
def right (r H : Nat) : Point r H := ⟨H+1,0,by change H+1 < H+2; omega⟩

theorem lt_initial (r H : Nat) : lt (left r H) (right r H) :=
  ⟨0, by change H < H+2; omega, Nat.lt_succ_self _, Nat.lt_succ_self _⟩

theorem size (r H t : Nat) : H+2 ≤ (stage r H t).width :=
  width_mono (Nat.zero_le t)

theorem pin (r H t : Nat) {x : Nat} (h : x < H) : (stage r H t).pos x = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stage_succ,Stage.next]
    split
    · next e =>
      have bd := size r H t
      have gate := permitted rfl e
      rw [(stage r H t).pos_old _ e (show x < (stage r H t).width by omega),ih,Price.old_of_lt (Nat.lt_of_lt_of_le h gate.1)]
    exact ih

theorem is_pin {t a} (ha : a < (stage r H t).width) :
    (stage r H t).pos a < H ↔ a < H := by
  constructor
  · intro h
    have b := (stage r H t).slot ha
    have eq := (stage r H t).unique b ha (pin r H t h)
    rwa [eq] at h
  · intro h
    rwa [pin r H t h]

theorem top (x : Point r H) : x = right r H ∨ lt x (right r H) := by
  obtain ⟨t,hx⟩ := x.born
  have hi (u) : H+1 < (stage r H u).width := size r H u
  have tail (u) : (stage r H u).pos (H+1) + 1 = (stage r H u).width := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [stage_succ,Stage.next]
      split
      · next h =>
        rw [(stage r H u).pos_old _ h (hi u),Price.old_of_ge (by
          have := (stage r H u).slot h.2.2.1.1
          omega)]
        change _ = (stage r H u).width + (_ - _)
        omega
      · exact ih
  have h := (stage r H t).slot hx
  have b := tail t
  by_cases e : (stage r H t).pos x.name = (stage r H t).pos (H+1)
  · exact .inl (Point.ext ((stage r H t).unique hx (hi t) e))
  exact .inr ⟨t,hx,hi t,show (stage r H t).pos x.name < (stage r H t).pos (H+1) by omega⟩

end OneY.PairPTO.Window
