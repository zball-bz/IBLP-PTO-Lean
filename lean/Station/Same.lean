import Station.Category

/-! Replacing the endpoint of a current path. At a return in
cell s, only rows of smaller indices are demanded from the caller. -/
namespace GapStudy.Station
open GapStudy.Refutation Refutation.Lineage
variable {m s t n i j u v : ℕ} {a b c : Mark m} {B E : Book}

theorem Earlier.ne (h : Earlier a b) : a≠b := by
  rintro rfl
  rcases prev_or.mp h with p|p
  · exact Nat.lt_irrefl _ p.1
  exact Nat.lt_irrefl _ p.2.2.1

def Unmoved (f : Move a b) : Prop :=
  ∀ x, Earlier x a → f.act x=x

theorem Unmoved.on (a : Mark m) : Unmoved (Change.ident a) := fun _ _ => rfl

theorem Unmoved.same {f : Move a b} (h : Unmoved f) {c : Mark m} (e : Earlier c a)
    (k : Mark.prev c a) : Mark.prev c b := by
  have t : Mark.prev (f.act c) b := f.prior (i:=false) k
  rwa [h _ e] at t

structure Continues (s : ℕ) (a b : Mark m) : Prop where
  old : ∀ i x, (lineages m).prior i x a → (lineages m).prior i x b
  edges : ∀ ⦃j : ℕ⦄, j<s → ∀ ⦃x⦄ (d : Move x a), Arc j d →
    ∃ e : Move x b, Arc j e ∧ ∀ t, Earlier t x → e.act t=d.act t

namespace Continues

theorem refl (a : Mark m) (s : ℕ) : Continues s a a :=
  ⟨fun _ _ p => p,fun _ _ _ d k => ⟨d,k,fun _ _ => rfl⟩⟩

theorem trans (p : Continues s a b) (q : Continues s b c) : Continues s a c := by
  refine ⟨fun _ _ e => q.old _ _ (p.old _ _ e),?_⟩
  intro j t x f l
  obtain ⟨g,d,e⟩ := p.edges t _ l
  obtain ⟨h,a,b⟩ := q.edges t _ d
  exact ⟨h,a,fun _ u => (b _ u).trans (e _ u)⟩

open scoped Classical in
noncomputable def move (p : Continues s a b) : Move a b where
  act := fun x => if x=a then b else x
  prior := by
    intro j x e
    rw [if_neg (Earlier.ne (a:=x) (b:=a) ⟨j,e⟩)]
    exact p.old j x e
  inside := by
    intro y l j x e
    rw [if_neg (Earlier.ne l),if_neg (Earlier.ne (a:=x) (b:=a)
      (Lineage.Prev.trans (T:=lineages m) ⟨j,e⟩ l))]
    exact e

open scoped Classical in
theorem top_eq (p : Continues s a b) : p.move.act a=b := if_pos rfl

theorem unmoved (p : Continues s a b) : Unmoved p.move := by
  intro x h
  exact if_neg h.ne

theorem align (p : Continues (m+1) a b) : Align p.move := by
  intro x h d l
  obtain ⟨t,k,u⟩ := p.edges (Nat.lt_succ_self m) d l
  have q : ∃ t' : Move (p.move.act x) b, Arc m t' ∧
      ∀ z, Earlier z x → t'.act z=d.act z := by
    rw [p.unmoved x h]
    exact ⟨t,k,u⟩
  obtain ⟨r,i,f⟩ := q
  refine ⟨r,i,?_⟩
  intro z q
  change r.act (p.move.act z) = p.move.act (d.act z)
  rw [p.unmoved z (Lineage.Prev.trans (T:=lineages m) q h),p.unmoved _ (d.prev q),f z q]

theorem old_of_front (t : Front B E u (wall m i)) :
    ∀ j x, (lineages m).prior j x (key m B u i) → (lineages m).prior j x (key m E u i) := by
  intro j x p
  cases j
  · obtain ⟨z,a,l,e⟩ := prev_key.mp p
    refine prev_key.mpr ⟨z,a,by rw [← t.old _ z];exact l,e.trans ?_⟩
    exact (t.back z _).stamp
  obtain ⟨z,a,l,e⟩ := same_key.mp p
  have d : top m x.column < wall m i := slot_lt l (Nat.le_succ _)
  exact same_key.mpr ⟨z,a,l,e.trans (t.low d.le).stamp⟩

/-- Through the wall and the previous ordinary slots is enough. -/
theorem front (p : Front B E u (wall m i+s)) :
    Continues s (key m B u i) (key m E u i) := by
  have z := p.low (Nat.le_add_right _ _)
  refine ⟨old_of_front z,?_⟩
  intro j l x f e
  obtain ⟨h,t,d,r⟩ := e.unpack
  have t' := t.move (p.low (by unfold cell;omega : cell m i j ≤ wall m i+s))
  have p' := e.prev
  obtain ⟨i',h'⟩ := p'
  have x' := coordinates (show Earlier x (key m E u i) from ⟨i',old_of_front z i' x h'⟩)
  have g : ∃ k : Move x (key m E u i), Arc j k ∧ ∀ t, Earlier t x → k.act t=f.act t := by
    let k := forward t'.wire
    have t0 := along (Mark.available e.prev) e.grade t'
    have aux : ∀ y, Earlier y x → k.act y=f.act y := by
      intro y b
      rcases prev_or.mp b with v|v
      · exact (show k.act y=y from if_pos v.1).trans (d _ v).symm
      have q := v.2.2.1
      have b' := t.wire.lower q
      change (if y.level<x.level then y else key m E u (h y.column))=_
      rw [if_neg (not_lt_of_ge v.1.ge),r _ v]
      exact (z.low (slot_lt b' (Nat.le_succ _)).le).stamp.symm
    let P := fun a : Mark m => ∃ t : Move a (key m E u i),
      Arc j t ∧ ∀ y, Earlier y x → t.act y=f.act y
    exact Eq.mpr (congrArg P x') ⟨k,t0,aux⟩
  exact g

end Continues
end GapStudy.Station
