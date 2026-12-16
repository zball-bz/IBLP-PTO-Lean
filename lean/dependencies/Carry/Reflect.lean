import Carry.Bound

/-! Reflection on arbitrary finite supports, with no restriction on
the number of signatures or formulas read at the fixed public roots. -/
namespace OneY.PairPTO.Window
open Source (Request schedule fair)
variable {r H t k j : Nat} {p q x y z : Point r H}

def Anchor (p : Point r H) := p.name < H
def Free (x : Point r H) := H ≤ x.name
def Use (k : Nat) (p x y : Point r H) :=
  rel k p x y ∧ Free x ∧ (k < r ∨ Anchor p)

def fixedRoot (r : Nat) (a : Fin H) : Point r H :=
  ⟨a,0,show a.val < H+2 by omega⟩

theorem firstEdge {i : Nat} (l : i < r+1) (a : Fin H) :
    Use i (fixedRoot r a) (left r H) (right r H) :=
  ⟨⟨0,l,show a.val < H+2 by omega,⟨show H < H+2 by omega,
      Nat.lt_succ_self _,Nat.lt_succ_self _⟩,show a.val+1 ≤ H+1 by omega⟩,
      le_rfl,Or.inr a.isLt⟩

theorem root_lt {a b : Fin H} (h : a < b) :
    lt (fixedRoot r a) (fixedRoot r b) :=
  ⟨0,show a.val < H+2 by omega,show b.val < H+2 by omega,h⟩

theorem root_before {a : Fin H} (h : Free x) : lt (fixedRoot r a) x := by
  obtain ⟨t,hx⟩ := x.born
  have lo : H ≤ (stage r H t).pos x.name := le_of_not_gt fun e =>
    (not_lt_of_ge h) ((is_pin hx).mp e)
  refine ⟨t,show a.val < (stage r H t).width from a.isLt.trans_le (by
    have := size r H t; omega),hx,?_⟩
  change (stage r H t).pos a.val < _
  rw [pin r H t a.isLt]
  exact a.isLt.trans_le lo

theorem before_pin (l : lt p q) (hq : Anchor q) : Anchor p := by
  obtain ⟨t,h⟩ := l
  exact (is_pin h.1).mp (h.2.2.trans ((is_pin h.2.1).mpr hq))

theorem Use.weaker (h : Use k p x y) (l : lt q p) : Use k q x y :=
  ⟨rel_weaken l h.1,h.2.1,h.2.2.imp_right (before_pin l)⟩

theorem Use.down (h : Use k p x y) (l : j < k) : Use j x x y := by
  obtain ⟨t,u⟩ := h.1
  obtain ⟨a,b,c,d⟩ := u
  refine ⟨⟨t,l.trans a,c.1,c,?_⟩,h.2.1,Or.inl (by omega)⟩
  rw [(stage r H t).valid.lower l a c.2.2 ((stage r H t).slot c.2.1) (by omega)]

theorem Use.trans (h : Use k p x y) (g : Use k p y z) : Use k p x z := by
  obtain ⟨s,a⟩ := h.1
  obtain ⟨t,b⟩ := g.1
  let u := max s t
  have f := (edge_iff (Nat.le_max_left s t) a.2.1 a.2.2.1.1 a.2.2.1.2.1).mpr a
  have m := (edge_iff (Nat.le_max_right s t) b.2.1 b.2.2.1.1 b.2.2.1.2.1).mpr b
  obtain ⟨k',p',i,ii⟩ := f
  obtain ⟨_,_,o,oo⟩ := m
  refine ⟨⟨u,k',p',⟨i.1,o.2.1,i.2.2.trans o.2.2⟩,?_⟩,h.2⟩
  have eq := ((stage r H u).valid.layer k').same i.2.2 o.2.2 ((stage r H u).slot o.2.1)
  exact le_trans (le_min ii oo) (eq.le.trans (min_le_left _ _))

theorem present (s : Finset (Point r H)) : ∃ t, ∀ x ∈ s, x.Alive t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨t,l⟩ := ih
    obtain ⟨v,e⟩ := a.born
    refine ⟨max t v,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|m
    · exact Point.Alive.mono e (le_max_right _ _)
    exact (l _ m).mono (le_max_left _ _)

/-- The hypotheses and outputs mention only the permitted prices.
In particular no unrestricted public-layer Pair is used. -/
theorem reflect (s : Finset (Point r H)) (xx : x ∈ s) (bd : ∀ a ∈ s, lt a y)
    (pay : Use k p x y) :
    ∃ f : Point r H → Point r H,
      (∀ a ∈ s, ∀ b ∈ s, lt a b → lt (f a) (f b)) ∧
      (∀ a ∈ s, lt (f a) x) ∧
      (∀ a ∈ s, lt a x → f a = a) ∧
      (∀ a ∈ s, Free a → Free (f a)) ∧
      (∀ i q a b, q ∈ s → a ∈ s → b ∈ s → Use i q a b → Use i (f q) (f a) (f b)) ∧
      (∀ i q a, q ∈ s → a ∈ s → (i < k ∨ i = k ∧ lt q p) →
        Use i q a y → Use i (f q) (f a) x) := by
  classical
  obtain ⟨t₀,h₀⟩ := present (insert p (insert y s))
  let a : Request := ⟨k,p.name,x.name,y.name⟩
  obtain ⟨t,v,eq⟩ := fair a t₀
  have hp : p.Alive t := (h₀ p (by simp)).mono v
  have hy : y.Alive t := (h₀ y (by simp)).mono v
  have alive (b) (h : b ∈ s) := (h₀ b (by simp [h])).mono v
  let S := stage r H t
  have xh : H ≤ S.pos x.name := le_of_not_gt
    fun l => not_lt_of_ge pay.2.1 ((is_pin (alive x xx)).mp l)
  have base : active r H t = a := by
    have g : a.k < r ∨ S.pos a.p < H := pay.2.2.imp_right (is_pin hp).mpr
    unfold active request
    rw [eq,if_pos (show H ≤ (stage r H t).pos a.c ∧
      (a.k < r ∨ (stage r H t).pos a.p < H) from ⟨xh,g⟩)]
  have h : S.Edge a.k a.p a.c a.u := rel_at hp (alive x xx) hy pay.1
  have fire := stage_fire base h
  have before (b) (m : b ∈ s) : S.Before b.name a.u :=
    lt_at (alive _ m) hy (bd _ m)
  let f : Point r H → Point r H := fun b =>
    if m : b ∈ s then ⟨S.read a b.name,t+1,by rw [fire]; exact S.read_lt a h (before b m)⟩ else b
  have val (b) (m : b ∈ s) : (f b).name = S.read a b.name := by
    unfold f; erw [dif_pos m];rfl
  have fix (b) (m : b ∈ s) (l : lt b x) : f b=b := by
    apply Point.ext
    have lt : S.pos b.name < S.pos a.c := (lt_at (alive b m) (alive x xx) l).2.2
    rw [val _ m,Source.Stage.read,if_pos lt]
  have lock (b) (m : b ∈ s) (hb : Free b) : Free (f b) := by
    unfold Free
    rw [val _ m,Source.Stage.read]
    split
    · exact hb
    have len : H+2 ≤ S.width := size _ _ _
    omega
  have perm {b} (m : b ∈ s) (hb : Anchor b) : Anchor (f b) := by
    have l : lt b x := ⟨t,alive _ m,alive _ xx,((is_pin (alive _ m)).mpr hb).trans_le xh⟩
    rwa [fix _ m l]
  refine ⟨f,?_,?_,fix,lock,?_,?_⟩
  · intro b m c n l
    refine ⟨t+1,?_⟩
    rw [fire,val _ m,val _ n]
    exact S.read_before a h (before _ m) (before _ n) (lt_at (alive _ m) (alive _ n) l)
  · intro b m
    refine ⟨t+1,?_⟩
    rw [fire,val _ m]
    exact S.read_below a h (before _ m)
  · intro i q b c j l d e
    refine ⟨⟨t+1,?_⟩,lock _ l e.2.1,e.2.2.imp_right (perm j)⟩
    rw [fire,val _ j,val _ l,val _ d]
    exact S.read_edge a h (before _ j) (before _ l) (before _ d)
      (rel_at (alive _ j) (alive _ l) (alive _ d) e.1)
  · intro i q b j l cost e
    refine ⟨⟨t+1,?_⟩,lock _ l e.2.1,e.2.2.imp_right (perm j)⟩
    rw [fire,val _ j,val _ l]
    exact S.read_template a h (before _ j) (before _ l)
      (rel_at (alive _ j) (alive _ l) hy e.1)
      (cost.imp_right fun d => ⟨d.1,lt_at (alive _ j) hp d.2⟩)

#print axioms reflect
end OneY.PairPTO.Window
