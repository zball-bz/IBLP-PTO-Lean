import ZThree.Links

/-!
No objects are inserted at a successor other than the extensions
produced by one of the finitely many designated clauses. Out-of-list
request numbers give the empty set, already obtainable by difference.
-/
namespace GapStudy.ThreeSort.Local
open Function Space Program Production Ledger
variable {M : Model} {B : Alphabet M} {D : Basis M} {S : Space D}
    {x y z : Obj D}

theorem Program.active (B : Alphabet M) (p : List Clause) (i : M.N) :
    (∃ q ∈ p, ∀ (V : View M) x y z, fire B p i V x y z ↔ q.query V x y z) ∨
      ∀ (V : View M) x y z, ¬ fire B p i V x y z := by
  induction p generalizing i with
  | nil => exact .inr fun _ _ _ _ => id
  | cons q s ih =>
    rcases B.ar.pred i with rfl|⟨j,rfl⟩
    · exact .inl ⟨q,.head _,fun _ _ _ _ => by
        simp [fire,Ground.succ,Ground.zero,B.ar.succ_ne]⟩
    have e (V : View M) (x y z) :
        fire B (q::s) (B.succ j) V x y z ↔ fire B s j V x y z := by
      rw [fire]
      constructor
      · rintro (⟨l,_⟩|⟨n,l,v⟩)
        · exact (B.ar.succ_ne j l).elim
        exact B.ar.succ_inj l ▸ v
      exact fun v => .inr ⟨_,rfl,v⟩
    rcases ih j with ⟨t,h,u⟩|w
    · exact .inl ⟨_,.tail _ h,fun _ _ _ _ => (e _ _ _ _).trans (u _ _ _ _)⟩
    exact .inr fun _ _ _ _ v => w _ _ _ _ ((e _ _ _ _).mp v)

namespace Obj
def Result (S : Space D) (p : Clause) (a b x : Obj D) :=
  ∀ z, mem z x ↔ Inside S z ∧ On S (values z a b) p

theorem Result.unique {p : Clause} {a b : Obj D} (h : Result S p a b x)
    (k : Result S p a b y) : x=y := extensional fun z => (h z).trans (k z).symm

theorem new_tag {a : S.next.Label} (h : ¬Inside S (place S.next a)) :
    ∃ q, Tag D.B S.old (run D.B D.ops S.old) (Height.tip D.B) a.val q := by
  obtain ⟨i,m,b⟩ := birth a
  have e : i=Height.tip D.B := by
    rcases (S.h.succ_has _).mp m with t|⟨j,u,rfl⟩
    · exact t
    have w : S.old.has a.val := ⟨_,⟨m,(S.h.old_below_tip _).mpr ⟨_,u,rfl⟩⟩,b⟩
    obtain ⟨v,l⟩ := old_onto w
    exact (h ⟨v,(place_move _ _).symm.trans (congrArg _ (Subtype.ext l))⟩).elim
  subst i
  rw [S.next.valid.equation_row m] at b
  exact b

theorem new_formula {a : S.next.Label} (h : ¬Inside S (place S.next a)) :
    ∃ i x y, (Axis.arguments D.B S.old).has x ∧ (Axis.arguments D.B S.old).has y ∧
      ∀ z, mem z (place S.next a) ↔ ∃ j : S.Label, place S j=z ∧
        fire D.B D.ops i S.old x y (move S.le_next j).val := by
  obtain ⟨q,g⟩ := new_tag h
  obtain ⟨i,x,y,rfl,u,v⟩ := unfold_label g.2.1
  have b : (row D.B S.next.g (Height.tip D.B)).has a.val := by
    rw [S.next.valid.equation_row S.h.has_tip]
    exact ⟨_,g⟩
  have e (z) : S.next.model.mem z a.val ↔
      S.old.has z ∧ fire D.B D.ops i S.old x y z := by
    refine ((Section.full _).belongs S.next.valid.sound S.h.has_tip b).trans ?_
    rw [S.next.valid.equation_row S.h.has_tip]
    exact (tag_mem g).trans (Program.entry g.2.1)
  refine ⟨i,x,y,u,v,fun z => ?_⟩
  constructor
  · intro w
    obtain ⟨j,rfl⟩ := Inside.down (S:=S.next) (y:=place S.next a) ⟨a,rfl⟩ w
    obtain ⟨m,t⟩ := (e _).mp ((mem_at _ _).mp w)
    obtain ⟨k,l⟩ := old_onto m
    obtain rfl : move S.le_next k=j := Subtype.ext l
    exact ⟨_,(place_move _ _).symm,t⟩
  rintro ⟨j,rfl,t⟩
  rw [←place_move S.le_next j,mem_at]
  exact (e _).mpr ⟨old_image j,t⟩

theorem next_empty (n : ∀ x, ¬Inside S x) (h : Inside S.next x) : ∀ y, ¬mem y x := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨_,_,_,_,_,f⟩ := new_formula (a:=a) (n _)
  intro y u
  obtain ⟨i,e,_⟩ := (f _).mp u
  exact n _ ⟨i,e⟩

theorem next_result [Adequate D] (u : ∃ y, Inside S y) (h : Inside S.next x)
    (n : ¬Inside S x) :
    ∃ p ∈ D.ops, ∃ a b, Inside S a ∧ Inside S b ∧ Result S p a b x := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨_,j,rfl⟩ := u
  obtain ⟨i,x,y,r,s,f⟩ := new_formula (a:=a) n
  have pre (x) (r : (Axis.arguments D.B S.old).has x) :
      ∃ b : S.Label, (move S.le_next b).val=x :=
    old_onto (r.resolve_right fun m => m.1 ⟨_,old_image j⟩)
  obtain ⟨b,rfl⟩ := pre x r
  obtain ⟨c,rfl⟩ := pre y s
  rcases Program.active D.B D.ops i with ⟨p,k,v⟩|e
  · refine ⟨p,k,_,_,⟨b,rfl⟩,⟨c,rfl⟩,fun z => (f _).trans ?_⟩
    have m (d : S.Label) : fire D.B D.ops i S.old (move S.le_next b).val
        (move S.le_next c).val (move S.le_next d).val ↔
        On S (values (place S d) (place S b) (place S c)) p := by
      refine (v _ _ _ _).trans (Iff.trans ?_ (read_values p b c d))
      apply Iff.symm
      apply Clause.transfer _ S.first_map
      intro t
      unfold Clause.args
      split_ifs <;> exact mapped _ _
    constructor
    · rintro ⟨d,rfl,t⟩
      exact ⟨⟨_,rfl⟩,(m d).mp t⟩
    rintro ⟨⟨d,rfl⟩,t⟩
    exact ⟨_,rfl,(m d).mpr t⟩
  refine ⟨Clause.minus,Adequate.basis _ (by decide),_,_,⟨j,rfl⟩,⟨j,rfl⟩,fun z => (f _).trans ?_⟩
  exact iff_of_false (fun ⟨_,_,t⟩ => e _ _ _ _ t) (fun w => w.2.2 w.2.1)

end Obj
#print axioms Obj.next_result
end GapStudy.ThreeSort.Local
