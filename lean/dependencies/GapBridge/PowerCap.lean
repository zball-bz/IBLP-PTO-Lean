import GapBridge.Power

/-! Greatest-change prices for finite coefficient sequences. The model
argument uses just the displayed finitary cap law, including at the top. -/
namespace OmegaY.PTO.Gap.Power
open OneY.PairPTO OneY.PairPTO.ACA

structure Board (N : Type) where
  base : N → N → Prop
  ord : N → N → Prop
  big : N → N → N → Prop
  val : N → N → N
  less : N → N → Prop

namespace Board
variable {N : Type} (C : Board N)

def accept (u : Option N) (j : N) : Prop := ∀ i, u = some i → C.base j i
def low (u : Option N) (x y : N) := C.ord y x ∧ ∀ i, u = some i → ¬ C.big i y x

def Cap (u : Option N) (x : N) :=
  (∃ y, C.low u x y) → ∃ j, C.accept u j ∧
    ∀ y z, (y = x ∨ C.low u x y) → C.big j z y →
      C.ord z x ∧ (C.low u x z → C.less (C.val z j) (C.val y j))

def Good (P : N → Prop) (i : N) :=
  ∀ x, ¬P x → ∃ y, ¬P y ∧ C.big i y x
def Cost (P : N → Prop) (x j a : N) :=
  ∃ y, ¬P y ∧ (y = x ∨ C.ord y x) ∧ C.val y j = a

def OnOne (B : N → N → Prop) (P : N → Prop) :=
  (∀ x, (∀ y, B y x → P y) → P x) → ∀ x, P x

theorem transfer_one {D : (N → Prop) → Prop}
    (law : ∀ u x, C.Cap u x) (nat : Induct D C.less) (P : N → Prop)
    (dc : ∀ x j, D (fun a => ¬ C.Cost P x j a))
    (prev : OnOne C.base (C.Good P)) : OnOne C.ord P := by
  intro prog
  have improve (u : Option N) (x : N) (bad : ¬ P x)
      (ih : ∀ j, C.accept u j → C.Good P j) :
      ∃ y, ¬ P y ∧ ∃ i, u = some i ∧ C.big i y x := by
    by_contra failed
    have all_low (y : N) (n : ¬ P y) (lt : C.ord y x) : C.low u x y :=
      ⟨lt,fun i eq b => failed ⟨y,n,i,eq,b⟩⟩
    have exists_low : ∃ y, C.low u x y := by
      by_contra e
      exact bad (prog x (fun y yx => Classical.byContradiction (fun ny => e ⟨y,all_low y ny yx⟩)))
    obtain ⟨j,d,step⟩ := law u x exists_low
    have empty : ∀ a, ¬ C.Cost P x j a := by
      apply nat _ (dc x j)
      rintro _ earlier ⟨y,ny,byx,rfl⟩
      obtain ⟨z,nz,big⟩ := ih j d y ny
      obtain ⟨zx,dec⟩ := step y z (byx.imp id (all_low y ny)) big
      exact earlier _ (dec (all_low z nz zx)) ⟨z,nz,.inr zx,rfl⟩
    exact empty _ ⟨x,bad,.inl rfl,rfl⟩
  have all : ∀ i, C.Good P i := by
    apply prev
    intro i ih x nx
    obtain ⟨y,ny,t,eq,b⟩ := improve (some i) x nx (fun j l => ih j (l i rfl))
    exact ⟨y,ny,Option.some.inj eq ▸ b⟩
  intro x
  by_contra bad
  obtain ⟨_,_,i,e,_⟩ := improve none x bad (fun j _ => all j)
  contradiction

theorem induction {D : (N → Prop) → Prop}
    (law : ∀ u x, C.Cap u x)
    (prev : Induct D C.base) (nat : Induct D C.less)
    (dg : ∀ P, D P → D (C.Good P))
    (dc : ∀ P, D P → ∀ x j, D (fun a => ¬ C.Cost P x j a)) :
    Induct D C.ord := by
  intro P h prog
  exact C.transfer_one law nat P (dc P h) (prev _ (dg P h)) prog
end Board

def realBoard (B : ℕ → ℕ → Prop) : Board ℕ :=
  ⟨B,cmp B,high B,digit,(· < ·)⟩

variable {B : ℕ → ℕ → Prop} [IsWellOrder ℕ B] {x y z i j : ℕ}

theorem max_index (B : ℕ → ℕ → Prop) [IsWellOrder ℕ B] {P : ℕ → Prop} (n : ℕ)
    (bound : ∀ j, P j → j < n) (h : ∃ j, P j) : ∃ j, P j ∧ ∀ t, P t → ¬ B j t := by
  induction n generalizing P with
  | zero => obtain ⟨i,a⟩ := h; exact (Nat.not_lt_zero _ (bound _ a)).elim
  | succ n ih =>
    by_cases e : P n
    · by_cases u : ∃ i, P i ∧ B n i
      · let S := fun i => P i ∧ B n i
        have l (i : ℕ) (p : S i) : i < n := by
          have := bound i p.1
          have neq : n ≠ i := fun e => (irrefl (r:=B) n) (e.symm ▸ p.2)
          omega
        obtain ⟨j,⟨v,t⟩,big⟩ := ih (P:=S) l u
        exact ⟨j,v,fun m q d => big m ⟨q,_root_.trans t d⟩ d⟩
      exact ⟨n,e,fun t l k => u ⟨t,l,k⟩⟩
    refine ih (P:=P) ?_ h
    intro t ht
    have := bound t ht
    have : t ≠ n := fun h => e (h ▸ ht)
    omega


theorem chain (a : cmp B x y) (b : cmp B y z) : cmp B x z := by
  obtain ⟨i,l,eq⟩ := a
  obtain ⟨j,r,same⟩ := b
  rcases trichotomous_of B i j with t|rfl|t
  · exact ⟨j,(eq j t).trans_lt r,fun k u => (eq k (_root_.trans t u)).trans (same k u)⟩
  · exact ⟨i,l.trans r,fun k u => (eq k u).trans (same k u)⟩
  · exact ⟨i,l.trans_eq (same i t),fun k u => (eq k u).trans (same k (_root_.trans t u))⟩

theorem cap (u : Option ℕ) (x : ℕ) : (realBoard B).Cap u x := by
  let C := realBoard B
  let P := fun j => digit x j ≠ 0 ∧ C.accept u j
  have hit {y : ℕ} (l : C.low u x y) : ∃ i, At B y x i ∧ P i := by
    obtain ⟨i,v⟩ := l.1
    have h := v.1
    exact ⟨i,v,by omega,fun t a => Classical.byContradiction (fun d => l.2 t a ⟨i,v,d⟩)⟩
  rintro ⟨y,h⟩
  obtain ⟨i,hi,p⟩ := hit h
  obtain ⟨j,⟨_,ok⟩,top⟩ := max_index B (P:=P) x
    (fun _ hp => lt_of_not_ge fun t => hp.1 (small t)) ⟨i,p⟩
  have flat {y : ℕ} (l : y=x ∨ C.low u x y) {t : ℕ} (jt : B j t) : digit y t = digit x t := by
    rcases l with rfl|v
    · rfl
    obtain ⟨a,c,r⟩ := hit v
    apply c.2
    rcases trichotomous_of B a j with l|rfl|l
    · exact _root_.trans l jt
    · exact jt
    exact (top _ r l).elim
  refine ⟨j,ok,?_⟩
  rintro y z yx ⟨a,e,n⟩
  refine ⟨yx.elim (fun l => l ▸ (show cmp B z y from ⟨a,e⟩))
    (fun l => chain ⟨a,e⟩ l.1),?_⟩
  intro zx
  rcases trichotomous_of B a j with t|rfl|t
  · exact (n t).elim
  · exact e.1
  exact (e.1.ne ((flat (.inr zx) t).trans (flat yx t).symm)).elim

theorem ordered (B : ℕ → ℕ → Prop) [IsWellOrder ℕ B] : IsWellOrder ℕ (cmp B) where
  wf := by
    have h : Induct (fun _ => True) (cmp B) :=
      (realBoard B).induction cap (fun _ _ step x => (inferInstance : IsWellOrder ℕ B).wf.induction x step)
        (fun _ _ step x => Nat.strong_induction_on x step) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    exact ⟨h (Acc (cmp B)) trivial (fun x ih => Acc.intro x ih)⟩
  trichotomous x y p q := by
    apply inj
    by_contra no
    push Not at no
    obtain ⟨j,ne,g⟩ := max_index B (P:=fun i => digit x i ≠ digit y i) (max x y) (by
      intro t e
      by_contra! u
      exact e ((small (le_trans (le_max_left _ _) u)).trans
        (small (le_trans (le_max_right _ _) u)).symm)) no
    have eq (i) (a : B j i) : digit x i = digit y i :=
      Classical.byContradiction fun e => g i e a
    rcases lt_or_gt_of_ne ne with l|l
    · exact (p ⟨j,l,eq⟩).elim
    exact (q ⟨j,l,fun _ l => (eq _ l).symm⟩).elim

#print axioms ordered
end OmegaY.PTO.Gap.Power
