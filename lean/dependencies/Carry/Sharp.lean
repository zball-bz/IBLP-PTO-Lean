import Carry.Bottom

/-!
Sharpening the amount of public room. A geometric top reading at the
paying row also occurs at the destination, below at least one more
row. Thus even the last public root can be saved. We use one inert
column before the active part; its outgoing entries are all zero.
-/
namespace OneY.PairPTO.Window.Stamp.Sharp
open Ordinal
variable {r H m n t c u i x y z : ℕ} {P T : Prices} {S E : Scores}

/-- The extra position H is never a visible column. -/
def taper (r H : ℕ) : Prices := fun i x y =>
  if x=y then x+1 else if x<H+1 then 0 else if i<r then x+1 else x-H

theorem valid (r H n : ℕ) : (taper r H).Valid (r+1) n := by
  constructor
  · intro i hi
    constructor
    · intro x _;simp [taper]
    · intro x y xy _;unfold taper;split_ifs <;> omega
    intro x y z a b _
    have e : taper r H i x y=taper r H i x z := by simp [taper,a.ne,(a.trans b).ne]
    rw [e]
  intro i j x y ij jr xy _ e
  unfold taper at e ⊢
  split_ifs at e ⊢ <;> omega

theorem first (r H : ℕ) :
    Book r (H+1) (H+1) Scores.initial (taper r H) (original r (H+1)) := by
  refine ⟨Scores.initial_valid _ _,valid ..,?_⟩
  intro i hi
  have h := (initial r (n:=H+1) le_rfl).layer hi
  refine ⟨h.room,h.up,h.diag,h.pub,h.same,?_⟩
  intro x y t xy hy pay
  simp only [Scores.initial] at pay
  unfold Visible taper original
  split_ifs <;> omega

noncomputable abbrev Host (r H : ℕ) := model r H

theorem beginRow (r J : ℕ) :
    let H := J+1
    ∃ f, Model.Carries (Host r H) (taper r H) (H+1+(H+1)) f := by
  let H := J+1
  let A := seed r J
  obtain ⟨g,w⟩ := chain r J H
  let f := fun x => if x<H+H then g x else if x=H+H then A.init H else A.init (H+1)
  have ab : lt (A.init H) (A.init (H+1)) := A.start (by omega) (by unfold H;omega)
  have fix (x) (h : x<H) : f x=A.init x := by
    dsimp [f];rw [if_pos (by omega : x<H+H)];exact w.pins _ h
  have inc : ∀ {x y}, x<y → y<H+1+(H+1) → lt (f x) (f y) := by
    intro x y xy yb
    have t (x) (e : x<H+H) : lt (g x) (A.init H) := w.front e
    unfold f
    split_ifs <;> first | omega | exact ab | exact t _ (by omega) |
      exact lt_trans (t _ (by omega)) ab | exact w.mono xy (by change y<H+H; omega)
  refine ⟨f,fix,inc,?_⟩
  intro i p x y e h xy yb edge
  change Admits r H i p at e
  change y<H+1+(H+1) at yb
  have l : H+1≤x := by
    by_contra! d
    rw [taper,if_neg xy.ne,if_pos d] at edge;omega
  have px : p≤x := by
    unfold taper at edge
    split_ifs at edge <;> omega
  by_cases last : x=H+H
  · have topy : y=H+H+1 := by omega
    subst y x
    change Use i (f p) _ _
    have f0 : f (H+H)=A.init H := by simp [f]
    have f1 : f (H+H+1)=A.init (H+1) := by simp [f]
    rw [f0,f1]
    rcases e.2 with small|q
    · have full : Use i (A.init H) (A.init H) (A.init (H+1)) :=
        A.base ⟨e.1,Or.inl small⟩ le_rfl
      rcases px.eq_or_lt with eq|lt'
      · rw [eq,f0]; exact full
      exact full.weaker (f0 ▸ inc lt' (by omega))
    rw [fix _ q]
    exact A.base e q.le
  have early : x<H+H := by omega
  have ad : Admits r J i p := by
    refine ⟨e.1,?_⟩
    by_cases ir : i<r
    · exact .inl ir
    right
    rw [taper,if_neg xy.ne,if_neg (not_lt_of_ge l),if_neg ir] at edge
    unfold H at *;omega
  have carry : Use i (g p) (g x) (A.init H) := w.last ad px (by change H≤x;omega) early
  change Use i (f p) (f x) (f y)
  unfold f
  rw [if_pos (px.trans_lt early),if_pos early]
  split_ifs
  · exact w.each ad px (by change H≤x;omega) xy (by change y<H+H;omega)
  · exact carry
  have current : Use i (g p) (A.init H) (A.init (H+1)) := by
    rcases e.2 with s|b
    · exact (show Use i _ _ _ from A.base ⟨e.1,Or.inl s⟩ (Nat.le_refl H)).weaker (w.front (px.trans_lt early))
    rw [w.pins _ b]
    exact A.base e b.le
  exact carry.trans current

theorem reduced (b : Book r (H+1) n S P T) (cu : c<u) (un : u<n) (ki : i<r+1)
    (a : t+1≤S i c u) : Admits r H i (T i c t) := by
  refine ⟨ki,?_⟩
  rcases (Nat.le_of_lt_succ ki).eq_or_lt with e|l
  · right
    have c0 := b.layer ki
    have high : t+1 < S i u u := Nat.lt_of_le_of_lt a ((b.ok.layer ki).strict cu un)
    have left := c0.up un (Nat.lt_succ_self t) high
    have right := c0.pub e un high
    rw [c0.same cu.le un a];exact Nat.lt_of_lt_of_le left (Nat.le_of_lt_succ right)
  exact Or.inl l

#print axioms beginRow
#print axioms reduced
end OneY.PairPTO.Window.Stamp.Sharp
