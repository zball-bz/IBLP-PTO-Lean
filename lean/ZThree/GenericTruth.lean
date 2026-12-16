import ZThree.Generic

/-!
Truth in the generic reading. Negation and existential density
use only the decision property for ground subsets of P. Positive
truth for a bounded existential has a single actual witness. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P p q a : Obj D} {F H : Obj D → Prop}
    {I : Type} {R : I → Obj D → Prop} {B : I → Prop}

namespace Generic
variable (v : Generic W K P)

def TrueAt (v : Generic W K P) (F : Obj D → Prop) := ∃ p, v.has p ∧ F p

theorem truthDecide (t : Slice W P F) : ∃ p, v.has p ∧ (F p ∨ Deny P F p) := by
  obtain ⟨a,j,e⟩ := t
  exact v.held (fun _ h => (e _).trans (and_iff_right h)) j

theorem knows (t : Slice W P F) (k : v.has p) (h : Positive P F p) : v.TrueAt F := by
  obtain ⟨a,j,e⟩ := t
  exact v.accepts j (fun _ r => (e _).trans (and_iff_right r)) k fun q u =>
    (h _ u.1 u.2).imp fun _ g => ⟨⟨g.1,g.2.1⟩,g.2.2⟩

theorem denied (t : Slice W P F) (k : Persistent P F) :
    v.TrueAt (Deny P F) ↔ ¬v.TrueAt F := by
  constructor
  · rintro ⟨p,h,u⟩ ⟨q,g,l⟩
    obtain ⟨r,_,a,b⟩ := v.extend h g
    exact u ⟨_,a.1,a.2,k _ (v.legal g) l _ b⟩
  intro n
  obtain ⟨p,h,e⟩ := v.truthDecide t
  exact ⟨_,h,e.resolve_left fun f => n ⟨_,h,f⟩⟩

theorem positive (t : Slice W P F) (k : Persistent P F) :
    v.TrueAt (Positive P F) ↔ v.TrueAt F :=
  ⟨fun ⟨_,h,u⟩ => v.knows t h u,fun ⟨_,h,u⟩ => ⟨_,h,k.pos (v.legal h) u⟩⟩

theorem conj (k : Persistent P F) (l : Persistent P H) :
    v.TrueAt (fun p => F p ∧ H p) ↔ v.TrueAt F ∧ v.TrueAt H := by
  refine ⟨fun ⟨_,a,b,d⟩ => ⟨⟨_,a,b⟩,_,a,d⟩,?_⟩
  rintro ⟨⟨_,t,u⟩,_,w,e⟩
  obtain ⟨z,h,m,n⟩ := v.extend t w
  exact ⟨z,h,k _ (v.legal t) u _ m,l _ (v.legal w) e _ n⟩

theorem disj : v.TrueAt (fun p => F p ∨ H p) ↔ v.TrueAt F ∨ v.TrueAt H :=
  ⟨fun ⟨_,h,q⟩ => q.imp (fun l => ⟨_,h,l⟩) (fun l => ⟨_,h,l⟩),
    fun q => q.elim (fun ⟨_,h,e⟩ => ⟨_,h,.inl e⟩) fun ⟨_,h,e⟩ => ⟨_,h,.inr e⟩⟩

theorem fixed (b : Prop) : v.TrueAt (fun _ => b) ↔ b :=
  ⟨fun ⟨_,_,h⟩ => h,fun h => v.nonempty.imp fun _ m => ⟨m,h⟩⟩

theorem witness :
    v.TrueAt (fun p => ∃ x, B x ∧ R x p) ↔ ∃ x, B x ∧ v.TrueAt (R x) :=
  ⟨fun ⟨_,h,x,b,t⟩ => ⟨x,b,_,h,t⟩,fun ⟨x,b,_,h,t⟩ => ⟨_,h,x,b,t⟩⟩

theorem universal (t : Slice W P (fun p => ∃ x, B x ∧ Deny P (R x) p))
    (k : ∀ x, B x → Regular P (R x)) :
    v.TrueAt (fun p => ∀ x, B x → R x p) ↔ ∀ x, B x → v.TrueAt (R x) := by
  refine ⟨fun ⟨_,h,u⟩ x b => ⟨_,h,u x b⟩,?_⟩
  intro r
  obtain ⟨p,h,⟨x,b,n⟩|e⟩ := v.truthDecide t
  · obtain ⟨_,a,l⟩ := r x b
    obtain ⟨_,_,c,d⟩ := v.extend h a
    exact (n ⟨_,c.1,c.2,(k x b).keep _ (v.legal a) l _ d⟩).elim
  exact ⟨_,h,fun x b => (k x b).closed _ (v.legal h) fun q a l =>
    not_not.mp fun n => e ⟨_,a,l,x,b,n⟩⟩

theorem iff_held (k : v.has p) (r : Persistent P F) (s : Persistent P H)
    (h : ∀ q, Stronger P p q → (F q ↔ H q)) :
    v.TrueAt F ↔ v.TrueAt H := by
  constructor
  · rintro ⟨q,t,y⟩
    obtain ⟨u,a,b,c⟩ := v.extend k t
    exact ⟨u,a,(h _ b).mp (r _ (v.legal t) y _ c)⟩
  rintro ⟨q,t,y⟩
  obtain ⟨u,a,b,c⟩ := v.extend k t
  exact ⟨u,a,(h _ b).mpr (s _ (v.legal t) y _ c)⟩

end Generic

#print axioms Generic.denied
#print axioms Generic.universal
end GapStudy.ThreeSort.Local.Obj
