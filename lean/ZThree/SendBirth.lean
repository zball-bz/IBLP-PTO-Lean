import ZThree.StageIso

/-! Correspondence of the newly produced objects, including the
canonical order inside each stratum. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A S V : Space D} {t x y z a b : Obj D} {f : Obj D → Obj D}
    {i j : M.N}

namespace Collapse
variable (C : Collapse W A t f) (h : StageIso t f S V) (k : mem (Obj.ordinal S) t)
include C

include h in
theorem prior (m : HereAt t S x) (n : HereAt t S y) (r : HereAt t S a)
    (s : HereAt t S b) :
    Prior i (f x) (f y) j (f a) (f b) ↔ Prior i x y j a b := by
  unfold Prior
  rw [h.earlier _ _ m r,h.earlier _ _ n s,C.inject m.1 r.1]

include k in
theorem params (d : Principal S z i a b) (u : mem z t) : HereAt t S a ∧ HereAt t S b := by
  have q := d.parameters C.model.know k u (inside_ordinal.mp (C.inside k))
  exact ⟨⟨q.1,d.1.1⟩,⟨q.2,d.1.2.1⟩⟩

include h k in
theorem principal (d : Principal S z i a b) (u : mem z t) :
    Principal V (f z) i (f a) (f b) := by
  obtain ⟨l,r⟩ := C.params k d u
  obtain ⟨p,g,e⟩ := d.1.2.2
  refine ⟨⟨h.image _ l,h.image _ r,p,g,C.sends_result h k g.1 l r u e⟩,?_⟩
  rintro j c v ⟨t₁,t₂,q,w,m⟩ y
  obtain ⟨c,m₁,rfl⟩ := h.onto _ t₁
  obtain ⟨v,m₂,rfl⟩ := h.onto _ t₂
  obtain ⟨b,n,_,t,b'⟩ := C.recover_result h k w.1 m₁ m₂ m
  obtain rfl := (C.inject n u).mp b'
  exact d.2 j c v ⟨m₁.2,m₂.2,q,w,t⟩ ((C.prior h m₁ m₂ l r).mp y)

include h k in
theorem fresh_nonempty (n : ∃ x, Inside S x) :
    ∃ y, Inside V y := by
  obtain ⟨x,l,p⟩ := C.old_nonempty k n
  exact ⟨_,h.image x ⟨l,p⟩⟩

include h k in
theorem new_image (eq : f (Obj.ordinal S)=Obj.ordinal V)
    (m : mem x t) (d : NewAt S x) : NewAt V (f x) := by
  by_cases n : ∃ y, Inside S y
  · obtain ⟨i,a,b,p⟩ := principal_exists n d
    obtain ⟨q,r,g,u,l⟩ := (C.principal h k p m).1
    obtain ⟨w,v,e⟩ := realize u.1 q r
    have y := (Result.unique (x:=w) e l)
    refine ⟨y ▸ v,?_⟩
    intro j
    obtain ⟨z,b,r⟩ := h.onto _ j
    exact d.2 ((C.inject b.1 m).mp r ▸ b.2)
  have s : ∀ x, ¬Inside S x := fun x h => n ⟨x,h⟩
  have e : x=Obj.ordinal S := extensional fun z =>
    iff_of_false (next_empty s d.1 z) (next_empty s (ordinal_in S) z)
  rw [e,eq]
  exact layer_ordinal _

include h k in
theorem new_onto (eq : f (Obj.ordinal S)=Obj.ordinal V)
    (d : NewAt V z) : ∃ x, mem x t ∧ NewAt S x ∧ f x=z := by
  by_cases n : ∃ y, Inside V y
  · obtain ⟨p,g,a,b,q,r,m⟩ := next_result n d.1 d.2
    obtain ⟨a,u,rfl⟩ := h.onto _ q
    obtain ⟨b,v,rfl⟩ := h.onto _ r
    obtain ⟨x,t,l,_,rfl⟩ := C.recover_result h k g u v m
    exact ⟨x,t,⟨l,fun e => d.2 (h.image _ ⟨t,e⟩)⟩,rfl⟩
  have s : ∀ x, ¬Inside V x := fun x h => n ⟨x,h⟩
  have e : Obj.ordinal V=z := extensional fun w =>
    iff_of_false (next_empty s (ordinal_in V) w) (next_empty s d.1 w)
  exact ⟨_,k,layer_ordinal _,eq.trans e⟩

include h k in
theorem new_order (eq : f (Obj.ordinal S)=Obj.ordinal V) (m : mem x t) (n : mem y t)
    (l : NewAt S x) (p : NewAt S y) : before (f x) (f y) ↔ before x y := by
  by_cases w : ∃ z, Inside S z
  · obtain ⟨i,a,b,u⟩ := principal_exists w l
    obtain ⟨j,c,d,v⟩ := principal_exists w p
    obtain ⟨a',b'⟩ := C.params k u m
    obtain ⟨c',d'⟩ := C.params k v n
    have l' := C.new_image h k eq m l
    have p' := C.new_image h k eq n p
    exact (Principal.compare l' p' (C.principal h k u m) (C.principal h k v n)).trans
      ((C.prior h a' b' c' d').trans (Principal.compare l p u v).symm)
  have s : ∀ x, ¬Inside S x := fun x h => w ⟨x,h⟩
  have e : x=y := extensional fun z => iff_of_false (next_empty s l.1 z) (next_empty s p.1 z)
  rw [e]
  exact iff_of_false (irrefl _) (irrefl _)

end Collapse
#print axioms Collapse.new_image
#print axioms Collapse.new_onto
#print axioms Collapse.new_order
end GapStudy.ThreeSort.Local.Obj
