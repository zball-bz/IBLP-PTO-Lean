import GapBridge.FiniteLocations

/-!
Adapted from Phyrion1343/WO-PTO-Lean, revision
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
Source modules: CompPrice.
Changes: weaker starting edge, reindexed prices, and a bound
for each fixed signature. See the finite-multiples note.
-/
/-! Banded prices, with a separate static band for finite budgets
chosen after a natural input. The static bands do not require a bound
on public formula depth. -/
namespace OmegaY.PTO.Gap.Comp.Compact
open Aux Function OmegaY.Keys
open Prices (width)
variable {K r m k D L : ℕ} {X : Type} [LinearOrder X] {f g : X → X}

structure Setup (K r m D : ℕ) (X : Type) [LinearOrder X] where
  last : ℕ
  top : r≤last
  W : OpenBands (K+1) (last+1) X
  strong : Core.Strong W
  A : Locations X W.p
  pos : 0 < r
  sig : Signature K r m
  depth : ∀ i, (sig.body i).shape.depth ≤ D
  space : 20 ≤ D
  P : ℕ → ℕ → Prop

namespace Setup
abbrev State (T : Setup K r m D X) := World (width D) X T.A.sep

variable (T : Setup K r m D X)

def anchor (n : ℕ) := T.A.lower n

def lane (j : ℕ) := if r<j then T.last else j

def station (j d : ℕ) := if j=r+2 then T.A.upper d else if r<j then T.A.middle d else T.anchor d

theorem station_low {j} (l : j ≤ r) (n) : T.station j n=T.anchor n :=
  by rw [station,if_neg (by omega),if_neg (by omega)]

theorem station_below (j n) : T.station j n < T.A.sep := by
  unfold station
  split
  · exact T.A.bound _
  split
  · exact (T.A.gap _ 0).trans (T.A.bound _)
  exact T.A.below _

def fixed (j d : ℕ) : Prices.Price K X :=
  toLex (T.lane j,Anchors.constant K (T.station j d))

def ordBudget (d : ℕ) := T.fixed (r+2) d
def numBudget (d : ℕ) := T.fixed (r+1) d

theorem first_num (n : ℕ) : T.numBudget n < T.ordBudget 0 := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  refine .inr ⟨by simp [lane],Anchors.constant_strict K ?_⟩
  simp [station]
  exact T.A.gap _ _

def guard (p : F K r m) := T.fixed r (4*p.shape.depth+2)

def dyn (w : T.State) (j : ℕ) (t : Aux.Keys K X) (n : ℕ) : Prices.Price K X :=
  toLex (j,toLex fun i => ↑(w.slot (t i)
    (if i = Fin.last K then Prices.Grid.index D n else 0)))

def tick (d : Bool) : ℕ := if d then 0 else 1

def compound (w : T.State) (M : Compact.Mode K r X) (n : ℕ) (d : Bool) :=
  match M with
  | .outer => T.fixed r (4*n+tick d)
  | .localAt i t => T.dyn w i.val t (4*n+tick d)

def charge (w : T.State) (d : Bool) : Tag K r m X → Prices.Price K X
  | .query i t _ => T.dyn w i.val t (4*(D+1)+tick d)
  | .imp M _ p q => T.compound w M (max p.shape.depth q.shape.depth+1) d
  | .all M _ _ _ p => T.compound w M (p.shape.depth+1) d
  | _ => T.fixed 0 (tick d)

def Edge (p : Prices.Price K X) (x y : X) :=
  T.W.R (ofLex p).1 (ofLex p).2 x y

def FitsAt (p : Prices.Price K X) (x : X) := Fits (ofLex p).2 x

def inWorld (w : T.State) (p : Prices.Price K X) :=
  Allocation.Supported (ofLex p).2 w.points

def Pay (w : T.State) (p : Prices.Price K X) :=
  ∃ s, w.Site s ∧ T.Edge p s w.b

variable {T} {w u : T.State} {c x y : X} {p q : Prices.Price K X}

theorem Edge.lt (e : T.Edge p x y) : x < y := (T.W.valid e).2.2
theorem Edge.fit (e : T.Edge p x y) : FitsAt p x := (T.W.valid e).2.1
theorem Edge.later (e : T.Edge p x y) (l : T.Edge p y c) : T.Edge p x c :=
  T.strong.2 e l

theorem Edge.less (e : T.Edge p x y) (l : q < p) (fit : FitsAt q x) : T.Edge q x y :=
  T.strong.1 e (Prices.earlier.mp l) fit

theorem Edge.lower (e : T.Edge p x y) (l : q ≤ p) (fit : FitsAt q x) : T.Edge q x y := by
  rcases l.lt_or_eq with lt|rfl
  · exact e.less lt fit
  exact e

theorem Pay.lower (h : T.Pay w p) (l : q ≤ p)
    (fit : ∀ x, w.Site x → FitsAt q x) : T.Pay w q := by
  obtain ⟨s,a,e⟩ := h
  exact ⟨s,a,e.lower l (fit _ a)⟩

variable (T)
theorem fixed_lt {a b : ℕ} (j) (lt : a < b) : T.fixed j a < T.fixed j b :=
  by
    refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,Anchors.constant_strict K ?_⟩)
    unfold station;split
    · exact T.A.hi lt
    split
    · exact T.A.mid lt
    exact T.A.lo lt

theorem fixed_fit (j d) (h : T.A.sep < x) : FitsAt (T.fixed j d) x :=
  Anchors.constant_fits _ ((T.station_below _ _).trans h).le

theorem fixed_early (j d) {a : Fin (K+1)} {z : X}
    (h : (ofLex (T.fixed j d)).2 a = ↑z) : z < T.A.sep :=
  (WithTop.coe_injective h).symm.trans_lt (T.station_below j d)

theorem fixed_lower (j) (h : T.Pay w (T.fixed j k)) (le : L ≤ k) :
    T.Pay w (T.fixed j L) :=
  h.lower ((show StrictMono (T.fixed j) from fun _ _ => T.fixed_lt j).monotone le)
    (fun _ a => T.fixed_fit _ _ a.high)

theorem dyn_lt (w : T.State) (i : ℕ) (t : Aux.Keys K X) (h : Present w w.b t)
    {a b : ℕ} (lt : a < b) (bd : b ≤ width D) :
    T.dyn w i t a < T.dyn w i t b := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  refine .inr ⟨rfl,Fin.last K,?_,?_⟩
  · intro j hj
    simp only [Pi.toLex_apply,if_neg hj.ne]
  · simp only [Pi.toLex_apply,if_true,WithTop.coe_lt_coe]
    apply w.inside _ (h _).1
    change min a (width D) < min b (width D)
    omega


theorem base_lt (w : T.State) (t : Aux.Keys K X) (h : Present w w.b t) (i n d : ℕ) :
    T.fixed 0 d < T.dyn w i t n := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  rw [lane,if_neg (by omega)]
  cases i with
  | succ i => exact .inl (Nat.zero_lt_succ _)
  | zero =>
    refine .inr ⟨rfl,0,fun j l => (Fin.not_lt_zero _ l).elim,WithTop.coe_lt_coe.mpr ?_⟩
    apply (T.station_below _ _).trans
    apply lt_of_lt_of_le (w.high _ (h 0).1)
    exact (w.first _ (h 0).1).symm.trans_le ((w.inside _ (h 0).1).monotone (Fin.zero_le _))

theorem band (w : T.State) (d : Bool) (t : Tag K r m X) :
    (ofLex (T.charge w d t)).1 < r+1 := by
  have z : T.lane 0 = 0 := if_neg (by omega)
  have e : T.lane r = r := if_neg (by omega)
  cases t with
  | query i => exact Nat.lt_succ_of_lt i.isLt
  | imp M | all M =>
    cases M with
    | outer => exact e.trans_lt (Nat.lt_succ_self _)
    | localAt i => exact Nat.lt_succ_of_lt i.isLt
  | _ => exact z.trans_lt (Nat.zero_lt_succ _)

def Above (q : Prices.Price K X) : Prop := ∀ w d t, T.charge w d t < q

theorem above {q : Prices.Price K X} (l : r+1 ≤ (ofLex q).1) : T.Above q :=
  fun w d t => Prod.Lex.lt_iff.mpr (.inl ((T.band w d t).trans_le l))


theorem beyond (j d) (l : r+1 ≤ j) (n) : T.fixed r n < T.fixed j d := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  rw [lane,lane,if_neg (Nat.lt_irrefl _),if_pos (show r<j from l)]
  rcases T.top.eq_or_lt with e|e
  · refine .inr ⟨e,Anchors.constant_strict K ?_⟩
    rw [T.station_low (Nat.le_refl _) n]
    unfold station
    split
    · exact (T.A.prior n 0).trans (T.A.gap 0 d)
    rw [if_pos (show r<j from l)];exact T.A.prior _ _
  exact .inl e

theorem fixed_high (j d) (l : r+1 ≤ j) : T.Above (T.fixed j d) := by
  intro w u v
  have le : T.fixed r 0 < T.fixed j d := T.beyond j d l 0
  suffices h : T.charge w u v < T.fixed r 0 ∨ ∃ n, T.charge w u v=T.fixed r n by
    rcases h with h|⟨n,h⟩
    · exact h.trans le
    exact h.trans_lt (T.beyond _ _ l _)
  have e : T.lane r = r := if_neg (Nat.lt_irrefl _)
  have lo (i : Fin r) : i.val < T.lane r := i.isLt.trans_eq e.symm
  have z : T.lane 0 < T.lane r := by rw [e,lane,if_neg (by omega)];exact T.pos
  cases v with
  | query i => exact .inl (Prod.Lex.toLex_lt_toLex.mpr (.inl (lo i)))
  | imp M | all M =>
    cases M with
    | outer => exact .inr ⟨_,rfl⟩
    | localAt i => exact .inl (Prod.Lex.toLex_lt_toLex.mpr (.inl (lo i)))
  | _ => exact .inl (Prod.Lex.toLex_lt_toLex.mpr (.inl z))

theorem shift_high (w : T.State) (v : Aux.Keys K X) (h : Present w w.b v) (n : ℕ) :
    T.Above (T.dyn w r v n) := by
  intro u d t
  have st (j : ℕ) : T.fixed r j < T.dyn w r v n := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    refine .inr ⟨if_neg (by omega),0,fun i l => (Fin.not_lt_zero _ l).elim,
      WithTop.coe_lt_coe.mpr ?_⟩
    apply (T.station_below _ _).trans
    apply lt_of_lt_of_le (w.high _ (h 0).1)
    exact (w.first _ (h 0).1).symm.trans_le ((w.inside _ (h 0).1).monotone (Fin.zero_le _))
  cases t with
  | query i => exact Prod.Lex.toLex_lt_toLex.mpr (.inl i.isLt)
  | imp M | all M =>
    cases M with
    | outer => exact st _
    | localAt i => exact Prod.Lex.toLex_lt_toLex.mpr (.inl i.isLt)
  | _ => exact T.base_lt _ _ h _ _ _

theorem public_lt (w : T.State) (d : Bool) (v : Store K r m X) (p : F K r m) :
    T.charge w d (label .outer v p) < T.guard p := by
  have small (a : Atom K r m) :
      (ofLex (T.charge w d (evalAtom .outer v a))).1 < r := by
    have bottom : T.lane 0 < r := (show T.lane 0=0 by simp [lane]).trans_lt T.pos
    have bit (P : Prop) : (ofLex (T.charge w d (Tag.bit P))).1 < r := by
      unfold Tag.bit
      split <;> exact bottom
    cases a with
    | call j u =>
      rw [evalAtom]
      split
      · exact j.isLt
      · exact bottom
    | bot | mem => exact bottom
    | _ => exact bit _
  have t : tick d < 2 := by cases d <;> decide
  cases p with
  | atom a => exact Prod.Lex.lt_iff.mpr (.inl ((small a).trans_eq (show T.lane r=r by simp [lane]).symm))
  | imp p q | all _ _ p =>
    apply T.fixed_lt
    simp only [F.shape,Prices.Form.depth]
    omega

end Setup
end OmegaY.PTO.Gap.Comp.Compact
