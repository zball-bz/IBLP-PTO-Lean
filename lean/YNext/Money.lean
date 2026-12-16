import Carry.IntegerPoints

/-! Order labels in Phyrion's bounded fair construction. The order
is not the order of birth of names. The estimate uses the sharp
same-layer bound on this very construction. -/
namespace YNext.Priced
open OneY.PairPTO
variable {r H k i j l n m : ℕ}

structure Name (r H : ℕ) where
  raw : Window.Point r H

namespace Name
variable {p q x y z : Name r H}

theorem ext (e : x.raw=y.raw) : x=y := by cases x;cases y;congr

noncomputable def height (x : Name r H) : Ordinal.{0} := Ordinal.typein Window.lt x.raw

noncomputable instance : LinearOrder (Name r H) :=
  LinearOrder.lift' height (fun _ _ e => ext (Ordinal.typein_injective Window.lt e))

theorem less : x<y ↔ Window.lt x.raw y.raw := Ordinal.typein_lt_typein _

theorem rank (x : Name r H) : x.height < seedRank (r+2) :=
  (Ordinal.typein_lt_type Window.lt x.raw).trans (Window.Relax.each _ _)

theorem wf (r H : ℕ) : WellFounded (fun x y : Name r H => x<y) :=
  InvImage.wf height (wellFounded_lt : WellFounded (fun a b : Ordinal.{0} => a<b))

def free (x : Name r H) := Window.Free x.raw
def anchor (x : Name r H) := Window.Anchor x.raw

def pin (r : ℕ) (i : Fin H) : Name r H := ⟨Window.fixedRoot r i⟩
def first (r H : ℕ) : Name r H := ⟨Window.left r H⟩
def top (r H : ℕ) : Name r H := ⟨Window.right r H⟩

theorem first_free (r H) : (first r H).free := Nat.le_refl _
theorem top_free (r H) : (top r H).free := Nat.le_succ _
theorem is_pin (x : Name r H) (h : x.anchor) : x=pin r ⟨x.raw.name,h⟩ :=
  ext (Window.Point.ext rfl)

theorem before (a : x.anchor) (b : y.free) : x<y := by
  rw [is_pin x a]
  exact less.mpr (Window.root_before b)

theorem focus (b : y.free) (i : Fin H) : pin r i<y := less.mpr (Window.root_before b)
theorem lower (v : x≤y) (b : y.anchor) : x.anchor := by
  rcases v.eq_or_lt with e|e
  · rw [e];exact b
  exact Window.before_pin (less.mp e) b
theorem above (v : x≤y) (a : x.free) : y.free := by
  by_contra! h
  exact ((before (show y.anchor from Nat.lt_of_not_ge h) a).not_ge v)
theorem pin_lt {u v : Fin H} (h : u<v) : pin r u<pin r v :=
  less.mpr (Window.root_lt h)
theorem bottom : first r H<top r H := less.mpr (Window.lt_initial _ _)

end Name

structure Fee (r H : ℕ) where
  band : ℕ
  root : Name r H

variable {p q u : Fee r H} {x y z a b c : Name r H}
def Cost (p : Fee r H) (x y : Name r H) := Window.Use p.band p.root.raw x.raw y.raw

namespace Fee

def Before (p q : Fee r H) := p.band < q.band ∨ p.band=q.band ∧ p.root<q.root

def map (f : Name r H → Name r H) (p : Fee r H) : Fee r H := ⟨p.band,f p.root⟩

theorem Before.trans (h : Before p q) (l : Before q u) : Before p u := by
  rcases h with h|⟨h,v⟩ <;> rcases l with l|⟨l,w⟩
  · exact .inl (h.trans l)
  · exact .inl (h.trans_eq l)
  · exact .inl (h.trans_lt l)
  exact .inr ⟨h.trans l,v.trans w⟩

theorem Before.ne (h : Before p q) : p≠q := by
  rintro rfl;exact h.elim (Nat.lt_irrefl _) (fun w => lt_irrefl _ w.2)
end Fee

namespace Cost

theorem lt (e : Cost p x y) : x<y := Name.less.mpr (Window.rel_shape e.1).2.2
theorem root (e : Cost p x y) : p.root≤x :=
  (Window.rel_shape e.1).2.1.elim (fun q => (Name.ext q).le) (fun q => (Name.less.mpr q).le)
theorem left (e : Cost p x y) : x.free := e.2.1
theorem right (e : Cost p x y) : y.free := Name.above e.lt.le e.left

theorem cheaper (e : Cost p x y) (h : q.Before p) (l : q.root≤x) : Cost q x y := by
  rcases h with a|⟨a,b⟩
  · rcases l.eq_or_lt with f|f
    · unfold Cost;rw [f];exact Window.Use.down e a
    exact Window.Use.weaker (Window.Use.down e a) (Name.less.mp f)
  unfold Cost
  rw [a]
  exact Window.Use.weaker e (Name.less.mp b)

theorem follow (e : Cost p x y) (d : Cost p y z) : Cost p x z :=
  Window.Use.trans e d

theorem initial (l : k<r+1) (v : Fin H) :
    Cost ⟨k,Name.pin r v⟩ (Name.first r H) (Name.top r H) := Window.firstEdge l v

end Cost
#print axioms Name.rank
end YNext.Priced
