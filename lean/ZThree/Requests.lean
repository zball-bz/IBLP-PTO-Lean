import ZThree.Fusion

/-!
One request for each object of a potential hull. A request is made
dense and persistent on all inputs by asking for a decision about
its persistent part. On genuine inputs, already dense and
persistent, this leaves its intended positive outcome unchanged.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} {W : Scope D}
    {a b x y p q P t : Obj D} {R L : Obj D → Obj D → Prop}

def Stronger (P p q : Obj D) := mem q P ∧ Sub p q

theorem Stronger.refl (h : mem p P) : Stronger P p p := ⟨h,.refl _⟩
theorem Stronger.trans (h : Stronger P x y) (k : Stronger P y p) : Stronger P x p :=
  ⟨k.1,h.2.trans k.2⟩

def Persistent (P : Obj D) (F : Obj D → Prop) :=
  ∀ p, mem p P → F p → ∀ q, Stronger P p q → F q

def Dense (P : Obj D) (F : Obj D → Prop) :=
  ∀ p, mem p P → ∃ q, Stronger P p q ∧ F q

structure Request (P : Obj D) (R : Obj D → Obj D → Prop) : Prop where
  keep : ∀ x, Persistent P (R x)
  dense : ∀ x, Dense P (R x)

def HitIn (P : Obj D) (R : Obj D → Obj D → Prop) (t p : Obj D) :=
  ∀ x, mem x t → ∃ q, mem q t ∧ mem q P ∧ Sub q p ∧ R x q

theorem Request.and (h : Request P R) (k : Request P L) :
    Request P (fun x p => R x p ∧ L x p) := by
  constructor
  · exact fun x p v e q m => ⟨h.keep x p v e.1 q m,k.keep x p v e.2 q m⟩
  intro x p u
  obtain ⟨q,v,t⟩ := h.dense x p u
  obtain ⟨a,m,b⟩ := k.dense x q v.1
  exact ⟨a,v.trans m,h.keep _ _ v.1 t a m,b⟩

theorem HitIn.left (h : HitIn P (fun x p => R x p ∧ L x p) t p) : HitIn P R t p := by
  intro x m
  obtain ⟨q,l,u,k,a,_⟩ := h x m
  exact ⟨q,l,u,k,a⟩

theorem HitIn.right (h : HitIn P (fun x p => R x p ∧ L x p) t p) : HitIn P L t p := by
  intro x m
  obtain ⟨q,l,u,k,_,a⟩ := h x m
  exact ⟨q,l,u,k,a⟩

def Always (P : Obj D) (F : Obj D → Prop) (p : Obj D) :=
  ∀ q, mem q P → Sub p q → F q

def Decided (P : Obj D) (F : Obj D → Prop) (p : Obj D) :=
  F p ∨ ¬∃ q, mem q P ∧ Sub p q ∧ F q

def Settled (P : Obj D) (R : Obj D → Obj D → Prop) (x p : Obj D) :=
  Decided P (Always P (R x)) p

theorem always_persistent (P : Obj D) (F : Obj D → Prop) :
    Persistent P (Always P F) :=
  fun _ _ h _ t _ l k => h _ l (t.2.trans k)

theorem decided_persistent {F : Obj D → Prop} (h : Persistent P F) :
    Persistent P (Decided P F) := by
  rintro p m (t|n) q v
  · exact .inl (h p m t q v)
  exact .inr fun ⟨u,w,k,a⟩ => n ⟨u,w,v.2.trans k,a⟩

theorem decided_dense (P : Obj D) (F : Obj D → Prop) : Dense P (Decided P F) := by
  intro p h
  by_cases v : ∃ q, mem q P ∧ Sub p q ∧ F q
  · obtain ⟨q,l,k,w⟩ := v
    exact ⟨q,⟨l,k⟩,.inl w⟩
  exact ⟨p,.refl h,.inr v⟩

theorem settled_request (P : Obj D) (R : Obj D → Obj D → Prop) :
    Request P (Settled P R) :=
  ⟨fun _ => decided_persistent (always_persistent _ _),fun _ => decided_dense _ _⟩

theorem Settled.result (s : Settled P R x p) (h : mem p P)
    (k : Persistent P (R x)) (m : Dense P (R x)) : R x p := by
  rcases s with v|n
  · exact v p h (.refl _)
  obtain ⟨q,u,t⟩ := m p h
  exact (n ⟨q,u.1,u.2,fun _ b o => k _ u.1 t _ ⟨b,o⟩⟩).elim

variable [Adequate D]
theorem always_test (h : W.has P) (d : LocalRelation W R) :
    LocalRelation W (fun x p => Always P (R x) p) := by
  intro X τ x p a b
  refine Plain.forallPart false (Mark.const h) ?_
  intro Y υ π m y k
  exact (sub_plain (m.pull b) k).imp (d (m.pull a) k)

theorem decided_test (h : W.has P) (d : LocalRelation W R) :
    LocalRelation W (fun x p => Decided P (R x) p) := by
  intro X τ x p a b
  refine (d a b).or (Plain.neg (Plain.existsPart false (Mark.const h) ?_))
  intro Y υ π m y k
  exact (sub_plain (m.pull b) k).and (d (m.pull a) k)

theorem settled_test (h : W.has P) (d : LocalRelation W R) :
    LocalRelation W (Settled P R) := decided_test h (always_test h d)

#print axioms settled_request
#print axioms settled_test
end GapStudy.ThreeSort.Local.Obj
