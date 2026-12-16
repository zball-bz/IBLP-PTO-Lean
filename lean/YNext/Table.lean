import YNext.Dormant
import YNext.Sheet

/-! One physical ribbon per finite level. The last ribbon has
bounded spare capacity; all lower ones have their real height and one
extra pair. The interface stores only genuine parent cells. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}

open OneY OneY.RootGeometry OneY.PairPTO.Native
abbrev Mountains := ℕ → RowMountain
abbrev Grid := ℕ → Sizes
variable {M N : Mountains} {F G J : Grid} {d h : ℕ}


def shape (M : Mountains) (d h j : ℕ) : Sizes :=
  fun i => if i<d then (M i).height j+1 else h+1

def stop (M : Mountains) (d h j : ℕ) := tip (shape M d h j) (d+1)
def Par (M : Mountains) (l t j i : ℕ) := ((M l).row t).parent j=some i
def native (s : ZeroY.Expr) : Mountains := level (word s)

theorem Par.lt (e : Par M l t j i) : i<j := ((M l).row t).parent_left e
theorem Par.lo (e : Par M l t j i) : t≤(M l).height i := (M l).parent_endpoint e
theorem Par.hi (e : Par M l t j i) : t<(M l).height j := (M l).parent_source e

theorem shape_low (l : i<d) :
    shape M d h j i=(M i).height j+1 := if_pos l
theorem shape_top (M : Mountains) (d h j : ℕ) :
    shape M d h j d=h+1 := if_neg (lt_irrefl _)
theorem shape_pos (M : Mountains) (d h j i : ℕ) :
    0<shape M d h j i := by rw [shape];split <;> omega

structure Good (M : Mountains) (d h n : ℕ) : Prop where
  bound : ∀ j, j<n → (M d).height j≤h
  lower : ∀ {l t i j}, l≤d → j<n → Par M l t j i →
    ∀ m, m<l → (M m).rootAt ((M m).height i) j=i ∧ (M m).height i<(M m).height j

namespace Good
variable (a : Good M d h n)
include a
theorem size (l : i≤d) (q : j<n) : (M i).height j<shape M d h j i := by
  rcases l.eq_or_lt with rfl|e
  · rw [shape_top];exact Nat.lt_succ_of_le (a.bound _ q)
  rw [shape_low e];omega

theorem flow (u : l≤d) (q : j<n) (e : Par M l t j i) :
    Flows (shape M d h i) (shape M d h j) l := by
  intro m b
  have z := b.trans_le u
  rw [shape_low z,shape_low z]
  exact Nat.succ_le_succ (a.lower u q e _ b).2.le

theorem short (u : l≤n) : Good M d h l :=
  ⟨fun j p => a.bound j (p.trans_le u),
    fun i p e => a.lower i (p.trans_le u) e⟩

omit a in
theorem raw {s : ZeroY.Expr} (bound : ∀ j, j<n → (native s d).height j≤h) :
    Good (native s) d h n := by
  refine ⟨bound,?_⟩
  intro l t i j _ _ e m a
  exact (Numeric.active_parent_lower_root (word s) (K:=l) (d:=t) e a).symm
end Good

def Arrow (X : Diagram) (f g S T : Sizes) (l t : ℕ) :=
  Vertical X f (g ∘ crossing S T l) (pt S l t)

namespace Arrow
variable (a : Arrow X f g S T l t)
include a

theorem pivot (v : Flows S T l) : (line X (g (pt T l t))).pivot=f (pt S l t) := by
  have e := Band.Face.pivot a
  rwa [Function.comp_apply,v.after] at e

theorem large (v : Flows S T l) : 1<(line X (g (pt T l t))).period := by
  have e := Band.Face.large a
  rwa [Function.comp_apply,v.after] at e

theorem change (v : Flows S T l) (e : line Y (g (pt T l t))=line X (g (pt T l t))) :
    Arrow Y f g S T l t := by
  apply Band.Vertical.change a
  rwa [Function.comp_apply,v.after]

theorem reshape {U V : Sizes} (v : Agree S U l) (q : Agree T V l) :
    Arrow X f g U V l t := by
  unfold Arrow
  rw [←crossing_agree v q,←v.pt_eq le_rfl]
  exact a

end Arrow

def Calm (X : Diagram) (F : Grid) (S : Grid) (d j x : ℕ) :=
  (line X x).count≤2 ∨ (line X x).pivot<F 0 0 ∨
  ∃ i t, i<j ∧ Anchor (S i) d t ∧ (line X x).pivot=F i t

def Ports (X : Diagram) (F : Grid) (S : Grid) (i j l t : ℕ) :=
  Arrow X (F i) (F j) (S i) (S j) l (A t) ∧
  Arrow X (F i) (F j) (S i) (S j) l (B (t+1))

structure Draw (X : Diagram) (M : Mountains) (F : Grid) (d h n : ℕ)
    (endAt : Sizes) : Prop extends Band.Lines X F n endAt where
  clear : ∀ {j x}, j<n → x≤endAt j → Spare (shape M d h j) d x →
    Calm X F (shape M d h) d j (F j x)
  read : ∀ {i j l t}, l≤d → j<n → beta (shape M d h j) l t≤endAt j →
    Par M l t j i → Ports X F (shape M d h) i j l t

abbrev Full (X : Diagram) (M : Mountains) (F : Grid) (d h n : ℕ) :=
  Draw X M F d h n (stop M d h)

def Reads (d h : ℕ) (s : Numeric.GeneratedExpr) (X : Diagram) :=
  Path IBLP.D X ∧ Shallow (d+1) s.val ∧ Good (native s.val) d h s.val.values.length ∧
    ∃ F, Full X (native s.val) F d h s.val.values.length

theorem Calm.change {U : Grid} (a : Calm X F U d j x) (e : line Y x=line X x) :
    Calm Y F U d j x := by unfold Calm at *;rwa [e]

theorem beta_fit (u : l≤d) (q : t<S l) : beta S l t+1≤tip S (d+1) :=
  (beta_bound q).trans (tip_mon (Nat.succ_le_succ u))

theorem Draw.crop (a : Draw X M F d h n T) (valid : Good M d h n) (sub : Y <+: X)
    (l : m≤n) (sh : ∀ j, j<m → S j≤T j) (fit : ∀ j, j<m → F j (S j)≤Y.length) :
    Draw Y M F d h m S := by
  have eq {j x} (u : j<m) (p : x≤S j) (q : 0<x) : line Y (F j x)=line X (F j x) := by
    have t := a.col (u.trans_le l)
    exact (lineInitial sub ((t.le p (sh _ u)).trans (fit _ u)) (t.pos q (p.trans (sh _ u)))).symm
  refine ⟨⟨?_,fun q => fit _ q,?_⟩,?_,?_⟩
  · intro j b
    exact ((a.col (b.trans_le l)).slice (sh _ b)).trim sub (fit _ b)
  · intro i j p q
    exact ((a.col ((p.trans q).trans_le l)).le (sh _ (p.trans q)) le_rfl).trans_lt
      (a.sep p (q.trans_le l))
  · intro j x b q z
    exact (a.clear (b.trans_le l) (q.trans (sh _ b)) z).change (eq b q z.pos)
  intro i j v t u b q e
  have g := b.trans_le l
  have f := valid.flow u g e
  obtain ⟨α,β⟩ := a.read u g (q.trans (sh _ b)) e
  exact ⟨α.change f (eq b (by rw [beta_eq] at q;exact (Nat.le_succ _).trans q) (alpha_pos ..)),
    β.change f (eq b q (beta_pos ..))⟩

end YNext.Tower
