import ZThree.Conditions

/-! Extend a condition to a prescribed countable length. Any
represented set may specify the bits on the new interval. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P p q x y i j a : Obj D}

def WriteBit (a i y : Obj D) :=
  (mem i a ∧ y=bit D true) ∨ (¬mem i a ∧ y=bit D false)

theorem WriteBit.unique (m : WriteBit a i x) (n : WriteBit a i y) : x=y := by
  unfold WriteBit at *
  grind

theorem WriteBit.spec (w : WriteBit a i x) : x=bit D true ↔ mem i a := by
  rcases w with ⟨m,rfl⟩|⟨m,rfl⟩
  · exact iff_of_true rfl m
  exact iff_of_false (Ne.symm (bit_ne D)) m

namespace Forcing
variable (d : Forcing W K P)
include d

theorem lengthen (h : mem p P) (t : mem j (ordinal K)) (e : Sub (domain p) j) (v : W.has a) :
    ∃ q, mem q P ∧ Sub p q ∧ domain q=j ∧
      ∀ i, mem i j → ¬mem i (domain p) → (At q i (bit D true) ↔ mem i a) := by
  let F := fun i y => At p i y ∨ (¬mem i (domain p) ∧ WriteBit a i y)
  have u := d.mapped h
  have k := d.owned h
  have r : Link W F := by
    intro X τ i y l w
    have f := l.mem (Mark.const v)
    exact ((Mark.const k).entry l w).or
      ((l.mem (Mark.const (Scope.domain k))).neg.and
        ((f.and (w.eq (Mark.const (d.bits_mem true)))).or
          (f.neg.and (w.eq (Mark.const (d.bits_mem false))))))
  have g (i) (_ : mem i j) : ∃ y, mem y (bits D) ∧ F i y := by
    by_cases b : mem i (domain p)
    · obtain ⟨y,l,f⟩ := u.value b
      exact ⟨_,l,.inl f⟩
    by_cases m : mem i a
    · exact ⟨_,bit_mem _ true,.inr ⟨b,.inl ⟨m,rfl⟩⟩⟩
    exact ⟨_,bit_mem _ false,.inr ⟨b,.inr ⟨m,rfl⟩⟩⟩
  have l (i) (_ : mem i j) (y) (_ : mem y (bits D)) (z) (_ : mem z (bits D))
      (a : F i y) (b : F i z) : y=z := by
    rcases a with a|⟨m,a⟩ <;> rcases b with b|⟨n,b⟩
    · exact u.unique a b
    · exact (n (u.1.read a).1).elim
    · exact (m (u.1.read b).1).elim
    exact a.unique b
  obtain ⟨q,w,b,f⟩ := graph_of_link r (Scope.down d.data.first.1 t)
    (two_values d.data.toWorking).1 g l
  refine ⟨q,d.intro w t b,map_sub u ?_,domain_eq b,?_⟩
  · intro i y c
    obtain ⟨s,l⟩ := u.1.read c
    exact (f _ _).mpr ⟨e _ s,l,.inl c⟩
  intro i m n
  constructor
  · intro x
    rcases ((f _ _).mp x).2.2 with k|⟨_,a⟩
    · exact (n (u.1.read k).1).elim
    exact a.spec.mp rfl
  exact fun t => (f _ _).mpr ⟨m,bit_mem _ _,.inr ⟨n,.inl ⟨t,rfl⟩⟩⟩

theorem fill (h : mem p P) (t : mem i (ordinal K)) (n : ¬mem i (domain p)) (s : Bool) :
    ∃ q, mem q P ∧ Sub p q ∧ At q i (bit D s) := by
  have k := d.data.toWorking.succ_lt t
  have e : Sub (domain p) (adj i i) := by
    intro z m
    rcases comparable (d.length_ord h) (member_ord (ordinal_ord _) t) with v|r|l
    · exact (mem_adj _ _ _).mpr (.inl ((ordinal_ord _).2 _ t _ v _ m))
    · exact (mem_adj _ _ _).mpr (.inl (r ▸ m))
    exact (n l).elim
  let a := if s then adj i i else natObj D D.B.zero
  have u : W.has a := by
    unfold a
    split
    · exact Scope.down d.data.first.1 k
    exact d.data.numbers.zero
  obtain ⟨q,g,l,w,r⟩ := d.lengthen h k e u
  have m := r i (self_adj i) n
  cases s with
  | true => exact ⟨_,g,l,m.mpr (self_adj i)⟩
  | false =>
    obtain ⟨z,p',v⟩ := (d.mapped g).value (x:=i) (by rw [w];exact self_adj _)
    rcases bit_cases p' with rfl|rfl
    · exact ⟨_,g,l,v⟩
    exact (nat_zero i (m.mp v)).elim

theorem long (h : mem p P) (t : mem i (ordinal K)) :
    ∃ q, mem q P ∧ Sub p q ∧ mem i (domain q) := by
  by_cases m : mem i (domain p)
  · exact ⟨p,h,.refl _,m⟩
  obtain ⟨q,u,l,v⟩ := d.fill h t m false
  exact ⟨_,u,l,((d.mapped u).1.read v).1⟩

end Forcing
#print axioms Forcing.lengthen
#print axioms Forcing.fill
end GapStudy.ThreeSort.Local.Obj
