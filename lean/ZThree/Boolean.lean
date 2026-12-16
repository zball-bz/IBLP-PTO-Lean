import ZThree.Meeting

/-! Constant-domain forcing takes values in regular open sets of
conditions. Only the order on the represented set of conditions is
used here; no power set of it is taken in the working scope.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} {P p q : Obj D}
    {F G : Obj D → Prop} {X : Type} {L : X → Obj D → Prop} {A : X → Prop}

def Deny (P : Obj D) (F : Obj D → Prop) (p : Obj D) :=
  ¬ ∃ q, mem q P ∧ Sub p q ∧ F q

def Positive (P : Obj D) (F : Obj D → Prop) (p : Obj D) :=
  ∀ q, mem q P → Sub p q → ∃ r, mem r P ∧ Sub q r ∧ F r

structure Regular (P : Obj D) (F : Obj D → Prop) : Prop where
  keep : Persistent P F
  closed : ∀ p, mem p P → Positive P F p → F p

theorem Deny.keep (P : Obj D) (F : Obj D → Prop) : Persistent P (Deny P F) := by
  rintro p _ h q u ⟨r,e,l,k⟩
  exact h ⟨r,e,u.2.trans l,k⟩

theorem Deny.regular (k : Persistent P F) : Regular P (Deny P F) := by
  refine ⟨keep _ _,?_⟩
  rintro p _ h ⟨q,l,e,t⟩
  obtain ⟨r,u,v,n⟩ := h _ l e
  exact n ⟨r,u,.refl _,k _ l t _ ⟨u,v⟩⟩

theorem Positive.keep (P : Obj D) (F : Obj D → Prop) : Persistent P (Positive P F) :=
  fun _ _ t _ u _ h l => t _ h (u.2.trans l)

theorem Positive.hit (h : Positive P F p) (v : mem p P) :
    ∃ q, Stronger P p q ∧ F q := by
  obtain ⟨q,m,t,d⟩ := h _ v (.refl _)
  exact ⟨q,⟨m,t⟩,d⟩

theorem Positive.regular (P : Obj D) (F : Obj D → Prop) : Regular P (Positive P F) := by
  refine ⟨keep _ _,?_⟩
  intro p _ t q u v
  obtain ⟨r,l,m,h⟩ := t _ u v
  exact h _ l (.refl _) |>.elim fun s j => ⟨s,j.1,m.trans j.2.1,j.2.2⟩

theorem Persistent.pos (h : Persistent P F) (u : mem p P) (m : F p) :
    Positive P F p :=
  fun q l e => ⟨q,l,.refl _,h _ u m _ ⟨l,e⟩⟩

theorem Regular.complement (h : Regular P F) : Regular P (Deny P F) :=
  Deny.regular h.keep

theorem Regular.conj (d : Regular P F) (e : Regular P G) :
    Regular P (fun p => F p ∧ G p) := by
  refine ⟨fun _ m a _ h => ⟨d.keep _ m a.1 _ h,e.keep _ m a.2 _ h⟩,?_⟩
  intro p h t
  exact ⟨d.closed _ h (fun _ l g => (t _ l g).imp fun _ q => ⟨q.1,q.2.1,q.2.2.1⟩),
    e.closed _ h (fun _ l g => (t _ l g).imp fun _ q => ⟨q.1,q.2.1,q.2.2.2⟩)⟩

theorem all_regular (d : ∀ i, A i → Regular P (L i)) :
    Regular P (fun p => ∀ i, A i → L i p) := by
  refine ⟨fun _ m a _ h i t => (d i t).keep _ m (a i t) _ h,?_⟩
  intro p m h i t
  exact (d i t).closed _ m fun _ l g => (h _ l g).imp fun _ q => ⟨q.1,q.2.1,q.2.2 i t⟩

theorem const_regular (P : Obj D) (w : Prop) : Regular P (fun _ => w) := by
  refine ⟨fun _ _ h _ _ => h,?_⟩
  intro p m t
  obtain ⟨_,_,_,h⟩ := t _ m (.refl _)
  exact h

theorem double_deny (P : Obj D) (F : Obj D → Prop) (p : Obj D) :
    Deny P (Deny P F) p ↔ Positive P F p := by
  exact ⟨fun h q m t => not_not.mp fun n => h ⟨q,m,t,n⟩,
    fun h ⟨q,m,t,n⟩ => n (h q m t)⟩

theorem Regular.involutive (h : Regular P F) (m : mem p P) :
    Deny P (Deny P F) p ↔ F p :=
  (double_deny _ _ _).trans ⟨h.closed _ m,h.keep.pos m⟩

theorem Decided.fixed (d : Decided P F p) (k : Persistent P F)
    (u : mem p P) (l : Stronger P p q) : F q ↔ F p := by
  refine ⟨?_,fun h => k _ u h _ l⟩
  intro a
  exact d.resolve_right fun n => n ⟨_,l.1,l.2,a⟩

#print axioms Regular.involutive
#print axioms Positive.regular
end GapStudy.ThreeSort.Local.Obj
