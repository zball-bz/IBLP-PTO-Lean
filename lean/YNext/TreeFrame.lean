import OneYTruth.OmegaPTO.RowAddress
import OneYTruth.OmegaPTO.TableMixed

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section

/-! The columns here are ordered finite leaf sets and initial
segments of a common-address relation. No executable mountain,
numeric parent, or external order type is part of the data.
A vertex can have many incoming arrows at a leaf. -/
structure Frame where
  width : ℕ
  limit : Row
  leaves : ℕ→Finset Row
  arrow : Row→ℕ→ℕ→Prop

def Occurs (F : Frame) (x : Fin F.width) (a : Row) := a∈F.leaves x.val

def Blocked (S : Finset Row) (a b : Row) :=
  ∀ u∈S, a<u → b<u

structure Frame.Ordered (F : Frame) : Prop where
  positive : ∀ ⦃x a⦄, x<F.width → a∈F.leaves x → 1≤a
  bounded : ∀ ⦃x a⦄, x<F.width → a∈F.leaves x → a<F.limit
  shape : ∀ ⦃x y a⦄, F.arrow a x y → x<y ∧ y<F.width ∧ a∈F.leaves x ∧ a∈F.leaves y
  lower : ∀ ⦃x y a b⦄, F.arrow a x y → b∈F.leaves x → b≤a → F.arrow b x y
  chain : ∀ ⦃x y z a⦄, F.arrow a x y → F.arrow a y z → F.arrow a x z
  common : ∀ ⦃x y z a b⦄, F.arrow a x z → F.arrow b y z → x<y →
    Blocked (F.leaves y) b a → F.arrow a x y ∧ F.arrow a y z

structure Frame.Normal (F : Frame) : Prop extends F.Ordered where
  grows : ∀ ⦃x y a d⦄, F.arrow a x y → Row.bump a d<F.limit → Row.bump a d∈F.leaves y

def Ready (F : Frame) (β : Row) (x : Fin F.width) :=
  ∃ a d, Occurs F x a ∧ Row.bump a d=β

structure Path (F : Frame) (β : Row) (x y : Fin F.width) : Prop where
  normal : F.Normal
  src : Ready F β x
  low : β<F.limit
  each : ∀ a, Occurs F x a → a<β → F.arrow a x.val y.val

structure Peak (F : Frame) (d : Nat) (x : Fin F.width) (a : Row) : Prop where
  occurs : Occurs F x a
  max : ∀ b, Occurs F x b → Stem d a b → b.coeff d ≤ a.coeff d

def Saturates (F : Frame) (d : Nat) (a : Row) (x y : Fin F.width) : Prop :=
  Peak F d x a ∧ Path F (Row.bump a d) x y

variable {F G : Frame} {x y z : Fin F.width} {a b c α β : Row} {d j i K L : ℕ}

theorem Occurs.one (h : Occurs F x a) (o : F.Ordered) : (1 : Row)≤a :=
  o.positive x.isLt h

theorem Occurs.ready (h : Occurs F x a) (_n : F.Normal) : Ready F (Row.bump a d) x :=
  ⟨a,d,h,rfl⟩

theorem Occurs.peak (h : Occurs F x a) (d : Nat) :
    ∃ b, Peak F d x b ∧ Stem d a b := by
  let S := (F.leaves x.val).filter (Stem d a)
  have e : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨h,fun _ _ => rfl⟩⟩
  obtain ⟨v,p,b⟩ := S.exists_max_image id e
  obtain ⟨u,t⟩ := Finset.mem_filter.mp p
  exact ⟨v,⟨u,fun c m s => s.symm.coeff_le (b c (Finset.mem_filter.mpr ⟨m,t.trans s⟩))⟩,t⟩

theorem Ready.site (h : Ready F (Row.bump a d) x) :
    ∃ b, Occurs F x b ∧ Stem d a b ∧ a.coeff d=b.coeff d := by
  obtain ⟨u,j,t,e⟩ := h
  obtain rfl := bump_degree e
  exact ⟨u,t,fun _ l => bump_coeff_same e.symm l.le,bump_coeff_same e.symm le_rfl⟩

theorem Path.ready (h : Path F β x y) (n : F.Normal) : Ready F β x ∧ Ready F β y := by
  refine ⟨h.src,?_⟩
  obtain ⟨a,d,r,e⟩ := h.src
  exact ⟨a,d,(n.shape (h.each _ r ((Row.lt_bump a d).trans_eq e))).2.2.2,e⟩

theorem Path.lt (h : Path F β x y) (o : F.Ordered) : x<y := by
  obtain ⟨a,d,r,e⟩ := h.src
  exact (o.shape (h.each _ r ((Row.lt_bump a d).trans_eq e))).1

theorem Path.occurs (h : Path F β x y) (n : F.Normal) : Occurs F y β := by
  obtain ⟨a,d,r,e⟩ := h.src
  subst β
  exact n.grows (h.each _ r (Row.lt_bump a d)) h.low

theorem Path.descend (h : Path F β x y) (_n : F.Normal) (s : Ready F α x) (l : α<β) :
    Path F α x y := ⟨h.normal,s,l.trans h.low,fun _ r e => h.each _ r (e.trans l)⟩

theorem Path.trans (h : Path F β x y) (g : Path F β y z) :
    Path F β x z := by
  refine ⟨h.normal,h.src,h.low,?_⟩
  intro a t l
  have e := h.each _ t l
  exact h.normal.chain e (g.each _ (h.normal.shape e).2.2.2 l)

#print axioms Path.trans
#print axioms Occurs.peak
end
end YNext.TreeBook
