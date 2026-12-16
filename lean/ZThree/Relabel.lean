import ZThree.Isom

/-! Relabelling the finite operation menu. Clause truth is
preserved on arbitrary isomorphic preceding stages. -/
namespace GapStudy.ThreeSort.Local
open Function
open OmegaY.PTO.Gap.SetTree (Term)
open View
variable {M : Model} {B : Alphabet M} {S T : View M}
    {x y z u v w : M.R} {a b : M.N} {R : M.R → M.R → Prop}

theorem Clause.transfer (p : Clause) (h : View.Iso S T R)
    {σ τ : ℕ → M.R} (e : ∀ i, R (σ i) (τ i)) :
    p.eval S σ ↔ p.eval T τ := by
  induction p generalizing σ τ with
  | eq i j => exact h.equiv _ _ _ _ (e i) (e j)
  | mem i j => exact h.edge _ _ _ _ (e i) (e j)
  | earlier i j => exact h.order _ _ _ _ (e i) (e j)
  | neg _ ih => exact not_congr (ih e)
  | and _ _ ih jh => exact and_congr (ih e) (jh e)
  | ex j p ih =>
    have f (x y) (a : R x y) :
        p.eval S (update σ j x) ↔ p.eval T (update τ j y) := by
      apply ih
      intro i
      by_cases n : i=j
      · simpa [n] using a
      rw [update_of_ne n,update_of_ne n]
      exact e i
    rw [eval,eval]
    constructor
    · rintro ⟨x,u,t⟩
      obtain ⟨y,r⟩ := h.forth x u
      exact ⟨_,h.right _ _ r,(f _ _ r).mp t⟩
    rintro ⟨y,v,t⟩
    obtain ⟨x,r⟩ := h.back y v
    exact ⟨_,h.left _ _ r,(f _ _ r).mpr t⟩

namespace Program

def Arg (B : Alphabet M) (S T : View M) (R : M.R → M.R → Prop) (x u : M.R) :=
  R x u ∨ ((¬∃ z, S.has z) ∧ (¬∃ z, T.has z) ∧ x=B.numeral B.zero ∧ u=B.numeral B.zero)

theorem arg_onto (B : Alphabet M) (h : View.Iso S T R) :
    Onto (Axis.arguments B S).has (Axis.arguments B T).has (Arg B S T R) := by
  constructor
  · rintro _ _ (e|⟨a,_,rfl,_⟩)
    · exact .inl (h.left _ _ e)
    exact .inr ⟨a,rfl⟩
  · rintro _ _ (e|⟨_,b,_,rfl⟩)
    · exact .inl (h.right _ _ e)
    exact .inr ⟨b,rfl⟩
  · rintro _ (a|⟨n,rfl⟩)
    · obtain ⟨v,m⟩ := h.forth _ a
      exact ⟨_,.inl m⟩
    refine ⟨_,.inr ⟨n,?_,rfl,rfl⟩⟩
    rintro ⟨_,a⟩
    obtain ⟨_,u⟩ := h.back _ a
    exact n ⟨_,h.left _ _ u⟩
  · rintro _ (a|⟨n,rfl⟩)
    · obtain ⟨v,m⟩ := h.back _ a
      exact ⟨_,.inl m⟩
    refine ⟨_,.inr ⟨?_,n,rfl,rfl⟩⟩
    rintro ⟨_,a⟩
    obtain ⟨_,u⟩ := h.forth _ a
    exact n ⟨_,h.right _ _ u⟩
  rintro _ _ _ _ (e|⟨n,_,rfl,rfl⟩) (q|⟨m,_,rfl,rfl⟩)
  · exact h.equiv _ _ _ _ e q
  · exact (m ⟨_,h.left _ _ e⟩).elim
  · exact (n ⟨_,h.left _ _ q⟩).elim
  rfl

theorem arg_order (h : View.Iso S T R) (s : View.Good B S) (t : View.Good B T)
    (x₁ : Arg B S T R x u) (y₁ : Arg B S T R y v) :
    S.lt x y ↔ T.lt u v := by
  rcases x₁ with p|⟨n,m,rfl,rfl⟩
  · exact h.order _ _ _ _ p (y₁.resolve_right (fun r => r.1 ⟨_,h.left _ _ p⟩))
  exact iff_of_false (fun d => n ⟨_,(s.restricted _ _ d).1⟩)
    (fun d => m ⟨_,(t.restricted _ _ d).1⟩)

theorem fire_eq (h : View.Iso S T R) (p : List Clause) (B : Alphabet M)
    (x₁ : Arg B S T R x u) (y₁ : Arg B S T R y v) (z₁ : R z w) (a : M.N) :
    fire B p a S x y z ↔ fire B p a T u v w := by
  have X := x₁.resolve_right (fun r => r.1 ⟨_,h.left _ _ z₁⟩)
  have Y := y₁.resolve_right (fun r => r.1 ⟨_,h.left _ _ z₁⟩)
  induction p generalizing a with
  | nil => rfl
  | cons q p ih =>
    have k : q.query S x y z ↔ q.query T u v w := by
      apply Clause.transfer _ h
      intro j
      unfold Clause.args
      split_ifs <;> assumption
    rw [fire,fire]
    exact or_congr (and_congr Iff.rfl k) (exists_congr fun j => and_congr Iff.rfl (ih j))

def Rename (B : Alphabet M) (S T : View M) (R : M.R → M.R → Prop) (q r : M.R) :=
  ∃ i x y u v, label B i x y=q ∧ label B i u v=r ∧ Arg B S T R x u ∧ Arg B S T R y v

theorem rename_iff (B : Alphabet M) :
    Rename B S T R (label B a x y) (label B b u v) ↔
      a=b ∧ Arg B S T R x u ∧ Arg B S T R y v := by
  constructor
  · rintro ⟨_,_,_,_,_,p,q,r⟩
    obtain ⟨rfl,rfl,rfl⟩ := label_unique p
    obtain ⟨rfl,rfl,rfl⟩ := label_unique q
    exact ⟨rfl,r⟩
  rintro ⟨rfl,p⟩
  exact ⟨_,_,_,_,_,rfl,rfl,p⟩

#print axioms Clause.transfer
#print axioms fire_eq
end Program
end GapStudy.ThreeSort.Local
