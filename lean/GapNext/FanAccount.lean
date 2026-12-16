import GapNext.FanOpen

/-! A weak inequality suffices on the final row of a sender. Equality at every lower row keeps all subsequent low seams coherent. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Fan
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

structure Account (n : ℕ) (D : Scores) (θ : O) where
  d : Separated n D
  tag : ℕ → ℕ → O
  up : ∀ {x i j}, x < n → i < j → j ≤ D 0 x x → tag x i < tag x j
  cap : ∀ {x}, x < n → tag x (D 0 x x) < θ
  carry : ∀ {x y i}, x≤y → y<n → i ≤ D 0 x y → tag y i ≤ tag x i
  same : ∀ {x y i}, x≤y → y<n → i ≤ D 0 x y → i < D 0 x x → tag y i = tag x i
  room : ∀ {a x}, Score.Full (D 0) n a x → Open n D a x →
     tag x (D 0 a a-1)+ω ≤ tag x (D 0 a a)

namespace Account
variable {θ : O} (B : Account n D θ)
def trim (l : m≤n) : Account m D θ where
  d := B.d.trim l
  tag := B.tag
  up e := B.up (e.trans_le l)
  cap e := B.cap (e.trans_le l)
  carry a e := B.carry a (e.trans_le l)
  same a e := B.same a (e.trans_le l)
  room f z := B.room ⟨f.le,f.valid.trans_le l,f.score⟩ (Open.trim z l)

theorem le (l : x < n) (a : i ≤ j) (t : j ≤ D 0 x x) : B.tag x i ≤ B.tag x j :=
  a.lt_or_eq.elim (fun s => (B.up l s t).le) (fun e => e ▸ le_rfl)

theorem tag_cap (l : x < n) (r : i ≤ D 0 x x) : B.tag x i < θ :=
  (B.le l r le_rfl).trans_lt (B.cap l)
end Account

namespace Account
variable {θ : O} (B : Account (u+1) D θ) (H : Charge D u c k j)
noncomputable section

def earlier (c x : ℕ) := B.tag x (D 0 c c-1)+1

def oldTag (c k x i : ℕ) :=
  if Score.branch (D 0) c k 0 x then
    if i<D 0 c c then B.tag x i else if i=D 0 c c then B.earlier c x else B.tag x (i-1)
  else B.tag x i

def nextTag (c k x i : ℕ) :=
  if x<u then B.tag x i else B.oldTag c k (orig c u x) i

include H

theorem tag_old (x i : ℕ) : B.nextTag c k (old c u x) i = B.oldTag c k x i := by
  rw [nextTag,orig_old H.lt]
  rcases lt_or_ge x c with t|t
  · rw [old_of_lt t,if_pos (t.trans H.lt),oldTag,if_neg (fun p => t.not_ge p.2.1)]
  rw [old_of_ge t,if_neg (by have := H.lt;omega)]

theorem earlier_lt (r : Score.branch (D 0) c k 0 x) (l : x<u+1) :
    B.earlier c x < B.tag x (D 0 c c) := by
  have e : Score.Full (D 0) (u+1) c x :=
    ⟨r.2.1,l,le_antisymm (H.sep.low.bound_le r.2.1 l) r.2.2⟩
  exact (add_lt_add_right one_lt_omega0 _).trans_le
    (B.room e (StarOpen (H.higher r.1) (Nat.le_of_lt_succ l)))

theorem earlier_room (r : Score.branch (D 0) c k 0 x) (l : x<u+1) :
    B.earlier c x+ω ≤ B.tag x (D 0 c c) := by
  have e : Score.Full (D 0) (u+1) c x :=
    ⟨r.2.1,l,le_antisymm (H.sep.low.bound_le r.2.1 l) r.2.2⟩
  rw [earlier,add_assoc,one_add_omega0]
  exact B.room e (StarOpen (H.higher r.1) (Nat.le_of_lt_succ l))

#print axioms earlier_lt
end
end Account
end Fan
end GapStudy.GapNext.Leaf

