import ZThree.VisibleSpace

/-! Checking the graph of a comparison between two stage histories.
All quantifiers after provision of the graph are low. -/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
open Function
variable {M : Model} {D : Basis M} {B : Alphabet M}
    {X Y : Type} {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X}
    {S T : X → Space D} {f : X → M.F} {r : ℕ}

namespace View
variable {A H : X → View M} {E R L : X → M.R → M.R → Prop}

theorem preserves (e : Two Γ E) (p : Two Γ R) (q : Two Γ L) :
    Simple Γ (fun w => ∀ x y z t, E w x y → E w z t → (R w x z ↔ L w y t)) := by
  refine allR ?_
  intro Y Δ π m x h
  refine allR ?_
  intro Z Θ ρ n y k
  refine allR ?_
  intro U Φ σ l z a
  refine allR ?_
  intro V Λ τ g t b
  let u := n.trans (l.trans g)
  let v := m.trans u
  have x' := u.real h
  have y' := (l.trans g).real k
  have z' := g.real a
  exact (e.test v x' y').imp ((e.test v z' b).imp ((p.test v x' z').iff (q.test v y' b)))

theorem emb_def (a : Visible Γ A) (d : Visible Γ H) (e : Two Γ E) :
    Simple Γ (fun w => Emb (A w) (H w) (E w)) := by
  have t : Simple Γ (fun w => ∀ x y, E w x y → (A w).has x ∧ (H w).has y) := by
    refine allR ?_
    intro Y Δ π m x h
    refine allR ?_
    intro Z Θ ρ n y k
    let u := m.trans n
    exact (e.test u (n.real h) k).imp ((a.has.test u (n.real h)).and (d.has.test u k))
  have c : Simple Γ (fun w => ∀ x, (A w).has x → ∃ y, E w x y) := by
    refine allR ?_
    intro Y Δ π m x h
    refine (a.has.test m h).imp (exR ?_)
    intro Z Θ ρ n y k
    exact e.test (m.trans n) (n.real h) k
  have z : Simple Γ (fun w => ∀ x y, E w x y → ∀ z, (H w).lt z y → ∃ u, E w u z) := by
    refine allR ?_
    intro Y Δ π m x h
    refine allR ?_
    intro Z Θ ρ n y k
    let u := m.trans n
    refine (e.test u (n.real h) k).imp (allR ?_)
    intro U Φ σ l z a
    refine (d.lt.test (u.trans l) a (l.real k)).imp (exR ?_)
    intro V Λ τ g p b
    exact e.test ((u.trans l).trans g) b (g.real a)
  refine (t.and (c.and ((preserves e a.mem d.mem).and ((preserves e a.lt d.lt).and z)))).congr ?_
  intro w
  exact ⟨fun ⟨p,k,m,l,b⟩ => ⟨e.atIndex w,fun _ _ h => (p _ _ h).1,fun _ _ h => (p _ _ h).2,
    k,m,l,b⟩, fun u => ⟨fun _ _ h => ⟨u.src _ _ h,u.tgt _ _ h⟩,u.full,u.edge,u.order,u.down⟩⟩

end View

namespace Space

structure Forward (Γ : Ctx M X) (S T : X → Space D) : Prop where
  le : ∀ x, S x ≤ T x
  graph : ∃ E, Two Γ E ∧ ∀ x, View.Emb (S x).model (T x).model (E x)

theorem Forward.comp (h : Forward Γ S T) (m : Map Δ Γ π) : Forward Δ (S ∘ π) (T ∘ π) := by
  obtain ⟨E,d,e⟩ := h.graph
  exact ⟨fun _ => h.le _,_,d.comp m,fun _ => e _⟩

theorem Forward.fixed {A H : Space D} (h : A ≤ H) :
    Forward Γ (fun _ => A) (fun _ => H) :=
  ⟨fun _ => h,_,Two.fixed (emb h).small,fun _ => emb h⟩

theorem Forward.moves (g : Forward Γ S T) {a : ∀ x, (S x).Label}
    (h : Real Γ (fun x => (a x).val)) :
    Real Γ (fun x => (move (g.le x) (a x)).val) := by
  obtain ⟨E,d,e⟩ := g.graph
  constructor
  intro Y Δ π m y p
  refine ((d.comp m).apply (h.comp m) (real p)).congr fun w => ?_
  have u := e (π w)
  have t := u.full _ (a (π w)).property
  let b : (T (π w)).Label := ⟨_,u.tgt _ _ t.choose_spec⟩
  have r := move_eq (g.le (π w)) (a (π w)) b u t.choose_spec
  constructor
  · intro k
    exact congrArg Subtype.val (move_eq _ _ ⟨_,u.tgt _ _ k⟩ u k)
  intro q
  rw [←q,r]
  exact t.choose_spec

theorem forwardDef {P : X → Space D → Prop} (s : Visible Γ S)
    (a : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ L, Visible Δ L → Forward Δ (S ∘ π) L → Exist (r+1) Δ (fun y => P (π y) (L y))) :
    Exist (r+1) Γ (fun x => ∃ T, S x ≤ T ∧ P x T) := by
  refine existsDef ?_
  intro Y Δ π m T t
  let V := fun y => ∃ f : M.F, ∃ _ : S (π y) ≤ T y,
    ∃ _ : View.Emb (S (π y)).model (T y).model (D.B.edge f), P (π y) (T y)
  have q : Exist (r+1) Δ V := by
    refine exF ?_
    intro Z Θ ρ n F k
    have st := s.comp (m.trans n)
    have tt := t.comp n
    refine dguard ((Height.le_positive st.height tt.height).weaken (Nat.succ_le_succ (Nat.zero_le r))) ?_
    intro W Λ σ l h
    have d := (View.emb_def st.model tt.model (Two.param D.B k)).comp l
    refine dguard (Simple.toDef d _ _) ?_
    intro U Ξ τ v e
    let w := (n.trans l).trans v
    exact a _ (m.trans w) _ (t.comp w) ⟨fun _ => h _,_,Two.param D.B ((l.trans v).fam k),e⟩
  exact q.congr fun _ => ⟨fun ⟨_,h,_,p⟩ => ⟨h,p⟩,fun ⟨h,p⟩ => ⟨_,h,emb h,p⟩⟩

end Space
#print axioms Space.forwardDef
#print axioms Space.Forward.moves
end GapStudy.ThreeSort.Local
