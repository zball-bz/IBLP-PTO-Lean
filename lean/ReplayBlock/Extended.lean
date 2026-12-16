import ReplayBlock.Projected

/-! Lifting the derivation, including the earlier rows needed to
reconstruct the restriction of a composite vertical arrow. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Tower (Warp)
variable {m u v w i j r s t x y z n l : ℕ} {D : Layout m} {B : Book} {f g : Fn}
  {a b c : Warp}

theorem compose_more (h : slack a f b i) (l : a.inc i≤b.inc (f i))
    (e : t≤a.inc i) :
    Agree (a i+t) (grow b c g ∘ grow a b f) (grow a c (g ∘ f)) := by
  intro x p
  rcases le_total x (a i) with p|q
  · exact (grow_comp h _ p).symm
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le q
  have z : y≤a.inc i := by omega
  rw [Function.comp_apply,grow_at z,grow_at (z.trans l),grow_at z]
  rfl

theorem change_more (e : Agree i f g) (h : t≤a.inc i) :
    Agree (a i+t) (grow a b f) (grow a b g) := by
  intro x u
  rcases le_total x (a i) with p|p
  · exact grow_agree _ _ e _ p
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le p
  have z : y≤a.inc i := by omega
  rw [grow_at z,grow_at z,e _ le_rfl]

theorem slackH (h : Wire m B s u i u j f) (a : Warp) : slack a f a i := by
  intro x l
  rw [h.small rfl l]

structure Extended (D : Layout m) (B : Book) (s u i v j : ℕ) (f : Fn) : Prop where
  edge : SentEdge D B s u i v j f
  space : slack (D.cols B u) f (D.cols B v) i
  extra : s=m+1 → Extra D B u i v j f

namespace Extended

theorem horizontal {h} (p : Wire m B s u i u j f)
    (q : Edge m (D.dest B) s (D.level u) (D.cols B u i) (D.level u) (D.cols B u j) h) :
    Extended D B s u i u j f :=
  ⟨q.jump.replace (raised_jump p),slackH p _,fun e => False.elim (Nat.lt_irrefl _ (p.terminal e))⟩

theorem replace (p : Extended D B s u i v j f) (e : Agree i f g) :
    Extended D B s u i v j g := by
  refine ⟨p.edge.replace (grow_agree _ _ e),fun x l => ?_,?_⟩
  · rw [←e x l.le];exact p.space x l
  intro a b c
  obtain ⟨d,t⟩ := p.extra a b c
  exact ⟨d,fun _ q r => (t _ q r).change (change_more e r)⟩

theorem comp (a : Extended D B s u i v j f) (b : Extended D B s v j w n g)
    (p : Wire m B s u i v j f) (q : Wire m B s v j w n g)
    (e : u=w ∨ 0 < i ∨ n=0) : Extended D B s u i w n (g ∘ f) := by
  have e0 : D.level u=D.level w ∨ 0<D.cols B u i ∨ D.cols B w n=0 := by
    rcases e with rfl|e|rfl
    · exact .inl rfl
    · exact .inr (.inl (e.trans_le ((D.cols B u).grows _)))
    exact .inr (.inr (D.cols B w).zero)
  refine ⟨(a.edge.comp b.edge e0).replace (grow_comp a.space).symm,
    fun x t => (a.space _ t).trans (b.space _ (p.lower t)),?_⟩
  intro l r t
  have y := q.terminal l
  have z := (q.vert y).2.2 l
  obtain ⟨ij,a1⟩ := a.extra l z.le t
  obtain ⟨jn,b1⟩ := b.extra l r (t.trans_eq ij)
  refine ⟨ij.trans jn,?_⟩
  intro k h u
  have v := (a1 k h u).comp (b1 k h (u.trans_eq ij)) (by omega)
  exact v.change (compose_more a.space (by rw [p.last,ij]) u)

theorem shift (a : Extended D B s u i u j f) (b : Extended D B s u j v n g)
    (p : Wire m B s u i u j f) (q : Wire m B s u j v n g) (e : u<v) :
    Extended D B s v (g i) v n (jump (g i) n) := by
  have t := a.edge.shift b.edge (D.level_mono e)
  rw [grow_base] at t
  exact horizontal (Wire.across _ _ (p.horiz rfl).2.1 (q.lower (p.progress rfl))) t

#print axioms comp
end Extended
end GapStudy.Station
