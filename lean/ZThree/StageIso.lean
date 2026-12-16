import ZThree.Submodel

/-! Lifting a finite generating clause through the collapse on
all older strata. Quantifiers ranging over the hull use its
Skolem witnesses, not a supposition that the hull is transitive.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A S V : Space D} {t x y z : Obj D} {f : Obj D → Obj D}
    {p : Clause}

def HereAt (t : Obj D) (S : Space D) (x : Obj D) := mem x t ∧ Inside S x

structure StageIso (t : Obj D) (f : Obj D → Obj D) (S V : Space D) : Prop where
  image : ∀ x, HereAt t S x → Inside V (f x)
  onto : ∀ y, Inside V y → ∃ x, HereAt t S x ∧ f x=y
  earlier : ∀ x y, HereAt t S x → HereAt t S y → (before (f x) (f y) ↔ before x y)

namespace Collapse
variable (C : Collapse W A t f)
include C

theorem lift_eval (h : StageIso t f S V) (σ : ℕ → Obj D) (a : ∀ i, HereAt t S (σ i))
    (p : Clause) : Eval (HereAt t S) σ p ↔ On V (f ∘ σ) p := by
  induction p generalizing σ with
  | eq i j => exact (C.inject (a i).1 (a j).1).symm
  | mem i j => exact (C.member (a i).1 (a j).1).symm
  | earlier i j => exact (h.earlier _ _ (a i) (a j)).symm
  | neg _ ih => exact not_congr (ih σ a)
  | and _ _ ih jh => exact and_congr (ih σ a) (jh σ a)
  | ex i p ih =>
    have q (y) (k : HereAt t S y) :
        Eval (HereAt t S) (update σ i y) p ↔ On V (update (f ∘ σ) i (f y)) p := by
      have l (j) : HereAt t S (update σ i y j) := by
        by_cases e : j=i
        · simpa [e] using k
        rw [update_of_ne e];exact a j
      have e : f ∘ update σ i y = update (f ∘ σ) i (f y) := by
        funext j
        by_cases c : j=i <;> simp [c]
      rw [ih _ l,e]
    rw [Eval,On]
    constructor
    · rintro ⟨x,l,k⟩
      exact ⟨_,h.image _ l,(q _ l).mp k⟩
    rintro ⟨y,l,k⟩
    obtain ⟨x,u,rfl⟩ := h.onto _ l
    exact ⟨x,u,(q _ u).mpr k⟩

theorem preserves_query (h : StageIso t f S V) (i : mem (Obj.ordinal S) t) (m : p ∈ D.ops)
    (a : HereAt t S x) (b : HereAt t S y) (k : HereAt t S z) :
    On S (values z x y) p ↔ On V (values (f z) (f x) (f y)) p := by
  have old : Region (level A) (fun w => before w (Obj.ordinal S)) = Inside S := by
    refine funext fun u => propext ?_
    exact (and_iff_right_of_imp (fun l => (mem_level _ _).mpr ((C.inside i).before l))).trans
      (before_ordinal _ _)
  have sub : Region t (fun w => before w (Obj.ordinal S)) = HereAt t S :=
    funext fun u => propext (and_congr Iff.rfl (before_ordinal _ _))
  have q := C.model.know.1 p m _ _ _ _ i a.1 b.1 k.1
  rw [old,sub,eval_on] at q
  have e : values (f z) (f x) (f y)=f ∘ values z x y := by
    funext j
    simp [values,apply_ite f]
  rw [e]
  refine q.trans (C.lift_eval h _ ?_ p)
  intro j
  unfold values
  split_ifs <;> assumption

theorem sends_result (h : StageIso t f S V) (i : mem (Obj.ordinal S) t) (m : p ∈ D.ops)
    (a : HereAt t S x) (b : HereAt t S y) (k : mem z t) (r : Result S p x y z) :
    Result V p (f x) (f y) (f z) := by
  intro v
  rw [C.rule _ k]
  constructor
  · rintro ⟨u,d,e,rfl⟩
    obtain ⟨l,q⟩ := (r _).mp e
    exact ⟨h.image _ ⟨d,l⟩,(C.preserves_query h i m a b ⟨d,l⟩).mp q⟩
  rintro ⟨v,q⟩
  obtain ⟨u,d,rfl⟩ := h.onto _ v
  exact ⟨_,d.1,(r _).mpr ⟨d.2,(C.preserves_query h i m a b d).mpr q⟩,rfl⟩

theorem recover_result (h : StageIso t f S V) (i : mem (Obj.ordinal S) t) (m : p ∈ D.ops)
    (a : HereAt t S x) (b : HereAt t S y) (r : Result V p (f x) (f y) z) :
    ∃ w, mem w t ∧ Inside S.next w ∧ Result S p x y w ∧ f w=z := by
  obtain ⟨w,k,d⟩ := realize m a.2 b.2
  have l := next_le.mpr (inside_ordinal.mp (C.inside i))
  have u := C.model.know.2.1 p m _ _ _ _ i a.1 b.1 ((mem_level _ _).mpr (k.up l))
    (extension_iff.mpr d)
  exact ⟨w,u,k,d,(C.sends_result h i m a b u d).unique r⟩

end Collapse
#print axioms Collapse.sends_result
#print axioms Collapse.recover_result
end GapStudy.ThreeSort.Local.Obj
