import YNext.TreeJunction

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}

/-! Weak states admit missing strict increments. Each real leaf has
one next jump, possibly to the right endpoint shared by all columns.
For a fixed key arity the last such jump advances the band. -/

def In (F : Frame) (x : ℕ) (a : Row) := a∈F.leaves x

structure Tail (F : Frame) (x : ℕ) (a : Row) (d : ℕ) : Prop where
  leaf : In F x a
  stop : ∀ ⦃b⦄, In F x b → a<b → Row.bump a d≤b

structure Adj (F : Frame) (x : ℕ) (a : Row) (d : ℕ) : Prop extends Tail F x a d where
  next : In F x (Row.bump a d) ∨ Row.bump a d=F.limit

structure Sound (F : Frame) (K : ℕ) : Prop extends Frame.Ordered F where
  first : ∀ ⦃x⦄, x<F.width → In F x 1
  height : ∀ ⦃x a i⦄, x<F.width → In F x a → K< i → a.coeff i=0
  follow : ∀ ⦃x a⦄, x<F.width → In F x a → ∃ d, d≤K ∧ Adj F x a d

structure Saved (F : Frame) (x : ℕ) (a : Row) (d : ℕ) : Prop extends Tail F x a d where
  ready : ∀ ⦃y⦄, F.arrow a x y → Row.bump a d<F.limit → In F y (Row.bump a d)

structure Strict (F : Frame) (K : ℕ) : Prop extends Sound F K where
  grows : ∀ ⦃x y a d⦄, F.arrow a x y → Row.bump a d<F.limit → In F y (Row.bump a d)

theorem Strict.full (g : Strict F K) : F.Normal := ⟨g.toOrdered,g.grows⟩
theorem Strict.protect (g : Strict F K) (t : Tail F x a d) : Saved F x a d :=
  ⟨t,fun _ e l => g.grows e l⟩

theorem Tail.lower (t : Tail F x a d) (p : j≤d) : Tail F x a j :=
  ⟨t.leaf,fun _ g h => (Row.bump_mono_exponent a p).trans (t.stop g h)⟩

theorem Tail.zero (t : In F x a) : Tail F x a 0 :=
  ⟨t,fun _ _ h => (Row.bump_mono_exponent a (Nat.zero_le _)).trans (Row.bump_last_le h)⟩

theorem Adj.bound (v : Adj F x a d) (h : F.Ordered) (l : x<F.width) : Row.bump a d≤F.limit :=
  v.next.elim (fun e => (h.bounded l e).le) Eq.le

theorem Tail.maximal (t : Tail F x a d) (v : In F x b) (h : b<Row.bump a d) : b≤a :=
  le_of_not_gt fun e => h.not_ge (t.stop v e)

theorem Tail.last {x : Fin F.width} (t : Tail F x.val a d) : LastRow F d x a :=
  ⟨t.leaf,fun _ h => t.maximal h⟩

theorem LastRow.tail {x : Fin F.width} (t : LastRow F d x a) : Tail F x.val a d :=
  ⟨t.1,fun _ h l => le_of_not_gt fun u => l.not_ge (t.2 _ h u)⟩

theorem Adj.maximal (v : Adj F x a d)
    (q : Tail F x a j) (w : Row.bump a j≤F.limit) : j≤d := by
  rw [←(Row.bump_strictMono_exponent a).le_iff_le]
  exact v.next.elim (fun t => q.stop t (Row.lt_bump _ _)) (fun e => w.trans_eq e.symm)

theorem Adj.unique (v : Adj F x a d) (w : Adj F x a j) (h : F.Ordered) (p : x<F.width) : d=j :=
  le_antisymm (w.maximal v.toTail (v.bound h p)) (v.maximal w.toTail (w.bound h p))

theorem Adj.blocked (v : Adj F x a d) (h : b<Row.bump a d) : Blocked (F.leaves x) a b :=
  fun _ t e => h.trans_le (v.stop t e)

theorem Blocked.prior {S : Finset Row} (h : b≤a) : Blocked S a b :=
  fun _ _ t => h.trans_lt t

theorem Blocked.le {S : Finset Row} (h : Blocked S a b) (v : b∈S) : b≤a :=
  le_of_not_gt fun e => (h _ v e).false

theorem Frame.Ordered.span (o : F.Ordered) (e : F.arrow a x y) (v : F.arrow b y z)
    (l : a≤b) : F.arrow a x z :=
  o.chain e (o.lower v (o.shape e).2.2.2 l)

theorem Frame.Ordered.clash (o : F.Ordered) (e : F.arrow a x z)
    (q : F.arrow b y z) (l : x<y) (r : Blocked (F.leaves y) b a) :
    F.arrow a x y ∧ F.arrow a y z ∧ a≤b :=
  let t := o.common e q l r
  ⟨t.1,t.2,r.le (o.shape t.1).2.2.2⟩

#print axioms Adj.unique
#print axioms Strict.full
end
end YNext.TreeBook
