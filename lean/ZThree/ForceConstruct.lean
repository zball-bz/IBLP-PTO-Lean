import ZThree.Focus

/-! Introduction rules for the forcing query language. Implication
with a ground antecedent is an ordinary conditional. For a varying
antecedent the conclusion must hold at all stronger conditions.
-/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D}
    {Γ Δ : Context W K P G} {π : Δ.domain → Γ.domain}
    {x y : Γ.domain → Obj D} {R S : Γ.domain → Obj D → Prop}
    {Q V : Γ.domain → Prop} {p : Obj D}

theorem Mark.eq (a : Mark Γ x) (b : Mark Γ y) : Static Γ (fun u => x u=y u) := by
  obtain ⟨i,t⟩ := a
  obtain ⟨j,h⟩ := b
  exact ⟨.eq i j,fun _ _ _ => by dsimp only;rw [t,h];rfl⟩

theorem Mark.mem (a : Mark Γ x) (b : Mark Γ y) : Static Γ (fun u => Obj.mem (x u) (y u)) := by
  obtain ⟨i,t⟩ := a
  obtain ⟨j,h⟩ := b
  exact ⟨.mem i j,fun _ _ _ => by dsimp only;rw [t,h];rfl⟩

theorem Mark.before (a : Mark Γ x) (b : Mark Γ y) :
    Static Γ (fun u => Obj.before (x u) (y u)) := by
  obtain ⟨i,t⟩ := a
  obtain ⟨j,h⟩ := b
  exact ⟨.order i j,fun _ _ _ => by dsimp only;rw [t,h];rfl⟩

theorem Mark.signal (n : ℕ) (a : Mark Γ x) (b : Mark Γ y) :
    Represents Γ (fun u p => (Γ.site u).symbols n (x u) (y u) p) := by
  obtain ⟨i,t⟩ := a
  obtain ⟨j,h⟩ := b
  exact ⟨.rel n i j,fun _ _ _ => by dsimp only;rw [t,h];rfl⟩

theorem Represents.dense (r : Represents Γ R) (x) (h : (Γ.site x).valid p) :
    Positive P (R x) p ↔ R x p := by
  obtain ⟨φ,k⟩ := r
  have v := (Γ.site x).canonical (Γ.read x) φ
  constructor
  · intro d
    refine (k _ _ h).mp (v.closed _ h.1 ?_)
    intro q a b
    obtain ⟨u,j,l,t⟩ := d _ a b
    exact ⟨u,j,l,(k _ _ ((Γ.site x).keeps h ⟨j,b.trans l⟩)).mpr t⟩
  intro t q a b
  have m : Stronger P p q := ⟨a,b⟩
  exact ⟨q,a,.refl _,(k _ _ ((Γ.site x).keeps h m)).mp (v.keep _ h.1 ((k _ _ h).mpr t) _ m)⟩

theorem Represents.and (r : Represents Γ R) (s : Represents Γ S) :
    Represents Γ (fun u p => R u p ∧ S u p) := by
  obtain ⟨φ,k⟩ := r
  obtain ⟨ψ,l⟩ := s
  exact ⟨.and φ ψ,fun _ _ h => and_congr (k _ _ h) (l _ _ h)⟩

theorem Represents.deny (r : Represents Γ R) :
    Represents Γ (fun u => Deny P (R u)) := by
  obtain ⟨φ,k⟩ := r
  refine ⟨.neg φ,?_⟩
  intro x p h
  unfold Focus.read
  rw [Pattern.eval,Deny]
  exact not_congr (exists_congr fun q => and_congr_right fun m =>
    and_congr_right fun l => k _ _ ((Γ.site x).keeps h ⟨m,l⟩))

theorem Represents.implies (r : Represents Γ R) (s : Represents Γ S) :
    Represents Γ (fun x p => ∀ q, Stronger P p q → R x q → S x q) := by
  refine (r.and s.deny).deny.congr ?_
  intro x p h
  constructor
  · intro t q u l
    refine (s.dense x ((Γ.site x).keeps h u)).mp ?_
    intro w m b
    exact not_not.mp fun d => t ⟨_,m,u.2.trans b,r.keep _ ((Γ.site x).keeps h u)
      ⟨m,b⟩ l,d⟩
  rintro t ⟨q,m,b,l,u⟩
  exact u ⟨q,m,.refl _,t _ ⟨m,b⟩ l⟩

theorem Static.congr (r : Static Γ Q) (e : ∀ u, Q u ↔ V u) : Static Γ V :=
  Represents.congr r fun _ _ _ => e _

theorem Static.neg (r : Static Γ Q) : Static Γ (fun u => ¬Q u) :=
  r.deny.congr fun _ _ h => ⟨fun t v => t ⟨_,h.1,.refl _,v⟩,fun t ⟨_,_,_,v⟩ => t v⟩

theorem Static.and (r : Static Γ Q) (s : Static Γ V) : Static Γ (fun u => Q u ∧ V u) :=
  Represents.and r s

theorem Static.or (r : Static Γ Q) (s : Static Γ V) : Static Γ (fun u => Q u ∨ V u) :=
  Static.congr (r.neg.and s.neg).neg fun _ => by tauto

theorem Static.imp (r : Static Γ Q) (s : Represents Γ R) :
    Represents Γ (fun u p => Q u → R u p) :=
  (r.implies s).congr fun u _ h =>
    ⟨fun t => t _ (.refl h.1),fun t _ m q => s.keep u h m (t q)⟩

theorem Static.arr (r : Static Γ Q) (s : Static Γ V) : Static Γ (fun u => Q u → V u) :=
  Static.imp r s

theorem Static.iff (r : Static Γ Q) (s : Static Γ V) : Static Γ (fun u => Q u ↔ V u) :=
  Static.congr ((r.arr s).and (s.arr r)) fun _ => iff_iff_implies_and_implies.symm

#print axioms Represents.implies
#print axioms Static.imp
end GapStudy.ThreeSort.Local.Obj.Engine
