import GapNext.TwinPull

/-! Leave a gap of width omega to the mass of each active child. One insertion below the old final row uses precisely the surviving overlap. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Book
open Classical
noncomputable def fee (G : Book) (D : Scores) (c u : ℕ) : O :=
  if h : ∃ t, Pair (u+1) D c t u then G.mass (u+(u-c)+1) (D.copy c u 1 0) c h.choose
  else 0

theorem fee_eq (G : Book) (d : Core (u+1) D) (e : Pair (u+1) D c t u) :
    G.fee D c u=G.mass (u+(u-c)+1) (D.copy c u 1 0) c t := by
  have h : ∃ t, Pair (u+1) D c t u := ⟨t,e⟩
  rw [fee,dif_pos h,d.limit h.choose_spec e]
end Book

structure Account (G : Book) (n : ℕ) (D : Scores) (θ : O) where
  fit : G.fits n D
  tag : ℕ → ℕ → O
  up : ∀ {x i j}, x < n → i < j → j ≤ D 0 x x → tag x i < tag x j
  cap : ∀ {x}, x < n → tag x (D 0 x x) < θ
  carry : ∀ {x y i}, x≤y → y<n → i ≤ D 0 x y → tag y i ≤ tag x i
  same : ∀ {x y i}, x≤y → y<n → i ≤ D 0 x y → i < D 0 x x → tag y i = tag x i
  room : ∀ {a x t}, Score.Full (D 0) n a x → Pressure n D a x t →
     tag x (D 0 a a-1)+ω ^ (G.mass n D a t) ≤ tag x (D 0 a a)

variable {G : Book}
namespace Account
variable {θ : O} (B : Account G n D θ)
def trim (l : m≤n) : Account G m D θ where
  fit := (G.cut B.fit l).1
  tag := B.tag
  up e := B.up (e.trans_le l)
  cap e := B.cap (e.trans_le l)
  carry a e := B.carry a (e.trans_le l)
  same a e := B.same a (e.trans_le l)
  room f z := (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
    (G.cutMass B.fit l _ _))).trans (B.room ⟨f.le,f.valid.trans_le l,f.score⟩ (z.trim l))

theorem le (l : x < n) (a : i ≤ j) (t : j ≤ D 0 x x) : B.tag x i ≤ B.tag x j :=
  a.lt_or_eq.elim (fun s => (B.up l s t).le) (fun e => e ▸ le_rfl)

theorem tag_cap (l : x < n) (r : i ≤ D 0 x x) : B.tag x i < θ :=
  (B.le l r le_rfl).trans_lt (B.cap l)
end Account

namespace Account
variable {θ : O} (B : Account G (u+1) D θ) (H : Billing G D u c k j)
noncomputable section

def earlier (c x : ℕ) := B.tag x (D 0 c c-1)+ω^(G.fee D c u)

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

include B in
theorem fee_lt (r : Score.branch (D 0) c k 0 x) (l : x<u+1) :
    ∃ t, Pressure (u+1) D c x t ∧ G.fee D c u<G.mass (u+1) D c t := by
  have h := H.higher r.1
  have p := Nat.le_of_lt_succ l
  by_cases e : ∃ t, Pair (u+1) D c t u
  · obtain ⟨t,g⟩ := e
    refine ⟨t,⟨g.first,?_⟩,?_⟩
    · rcases le_or_gt x t with w|w
      · exact .inl w
      exact .inr (H.d.reach w.le p H.un g.low)
    rw [G.fee_eq H.d g]
    have z := H.loses B.fit g
    rwa [H.zero r.1,show k=1 by have := r.1;have := H.tier;omega] at z
  refine ⟨u,⟨h,.inl p⟩,?_⟩
  rw [Book.fee,dif_neg e]
  exact one_pos.trans_le G.mass_min

theorem before (r : Score.branch (D 0) c k 0 x) (l : x<u+1) :
    ∃ α, G.fee D c u<α ∧ B.tag x (D 0 c c-1)+ω^α ≤ B.tag x (D 0 c c) := by
  have e : Score.Full (D 0) (u+1) c x :=
    ⟨r.2.1,l,le_antisymm (H.d.low.bound_le r.2.1 l) r.2.2⟩
  obtain ⟨t,h,a⟩ := B.fee_lt H r l
  exact ⟨_,a,B.room e h⟩

theorem earlier_lt (r : Score.branch (D 0) c k 0 x) (l : x<u+1) :
    B.earlier c x < B.tag x (D 0 c c) := by
  obtain ⟨_,e,p⟩ := B.before H r l
  exact (add_lt_add_right ((isNormal_opow one_lt_omega0).strictMono e) _).trans_le p

theorem earlier_room (r : Score.branch (D 0) c k 0 x) (l : x<u+1) {α : O}
    (e : B.tag x (D 0 c c-1)+ω^α ≤ B.tag x (D 0 c c)) :
    B.earlier c x+ω^α ≤ B.tag x (D 0 c c) := by
  obtain ⟨τ,q,p⟩ := B.before H r l
  have z {a : O} (s : G.fee D c u<a) :
      B.earlier c x+ω^a = B.tag x (D 0 c c-1)+ω^a := by
    rw [earlier,add_assoc,add_of_omega0_opow_le ((isNormal_opow one_lt_omega0).strictMono s) le_rfl]
  rcases lt_or_ge τ α with h|h
  · exact (z (q.trans h)).le.trans e
  exact (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone h)).trans ((z q).le.trans p)

#print axioms earlier_room
end
end Account
end Twin
end GapStudy.GapNext.Leaf
