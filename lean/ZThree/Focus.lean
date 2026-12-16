import ZThree.Patterns

/-! The domain of a fixed query is an actual limit stage above
omega. A context may vary that stage, the slot, the earlier table,
and all currently named parameters. A condition is admissible when
the endpoint is forced to be a position. -/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D}

structure Focus (W : Scope D) (K : Space D) (P G : Obj D) where
  stage : Space D
  bound : W.has (ordinal stage)
  limit : Limit stage
  higher : counts D < stage
  slot : Obj D
  number : Here slot
  history : Obj D
  stable : ∀ n x y, Regular P (Signals W K G history (ordinal stage) slot n x y)

namespace Focus
variable (s : Focus W K P G)
def valid (s : Focus W K P G) (p : Obj D) := mem p P ∧ Position W K (ordinal s.stage) p

def symbols (s : Focus W K P G) := Signals W K G s.history (ordinal s.stage) s.slot

theorem keeps {p q : Obj D} (m : s.valid p) (t : Stronger P p q) : s.valid q :=
  ⟨t.1,position_keep _ _ _ _ _ m.1 m.2 _ t⟩

theorem omega : Inside s.stage (omegaObj D) := inside_ordinal.mpr s.higher
theorem numeral (i : M.N) : Inside s.stage (natObj D i) := s.omega.down (nat_mem _ _)
theorem slot_inside : Inside s.stage s.slot := s.omega.down s.number

def read {X : Type} (v : X → Obj D) (p : Obj D) (φ : Pattern X) :=
  φ.eval P (level s.stage) s.symbols v p

theorem canonical {X : Type} (v : X → Obj D) (φ : Pattern X) :
    Regular P (fun p => s.read v p φ) := by
  induction φ with
  | eq | mem | order => exact const_regular _ _
  | rel => exact s.stable _ _ _
  | neg _ ih => exact (ih v).complement
  | and _ _ ih jh => exact (ih v).conj (jh v)
  | ex => exact Positive.regular _ _

end Focus

structure Context (W : Scope D) (K : Space D) (P G : Obj D) where
  domain : Type
  keys : Type
  site : domain → Focus W K P G
  read : domain → keys → Obj D
  inside : ∀ x i, Inside (site x).stage (read x i)

variable {Γ Δ Θ : Context W K P G} {π : Δ.domain → Γ.domain} {ρ : Θ.domain → Δ.domain}
    {x y : Γ.domain → Obj D} {R S : Γ.domain → Obj D → Prop}

def Mark (Γ : Context W K P G) (x : Γ.domain → Obj D) := ∃ i, ∀ u, x u=Γ.read u i

def Represents (Γ : Context W K P G) (R : Γ.domain → Obj D → Prop) :=
  ∃ φ : Pattern Γ.keys, ∀ u p, (Γ.site u).valid p →
    ((Γ.site u).read (Γ.read u) p φ ↔ R u p)

abbrev Static (Γ : Context W K P G) (Q : Γ.domain → Prop) :=
  Represents Γ (fun u _ => Q u)

structure Pull (Δ Γ : Context W K P G) (π : Δ.domain → Γ.domain) : Prop where
  same : ∀ u, Δ.site u=Γ.site (π u)
  marks : ∀ i, Mark Δ (fun u => Γ.read (π u) i)

theorem Mark.inside (a : Mark Γ x) (u : Γ.domain) : Inside (Γ.site u).stage (x u) := by
  obtain ⟨i,t⟩ := a
  rw [t];exact Γ.inside _ _

theorem Pull.mark (m : Pull Δ Γ π) (t : Mark Γ x) : Mark Δ (x ∘ π) := by
  obtain ⟨i,e⟩ := t
  obtain ⟨j,h⟩ := m.marks i
  exact ⟨j,fun _ => (e _).trans (h _)⟩

theorem Pull.refl (Γ : Context W K P G) : Pull Γ Γ id :=
  ⟨fun _ => rfl,fun i => ⟨i,fun _ => rfl⟩⟩

theorem Pull.trans (m : Pull Δ Γ π) (n : Pull Θ Δ ρ) : Pull Θ Γ (π ∘ ρ) :=
  ⟨fun u => (n.same u).trans (m.same _),fun i => n.mark (m.marks i)⟩

theorem Represents.comp (r : Represents Γ R) (m : Pull Δ Γ π) :
    Represents Δ (fun x => R (π x)) := by
  obtain ⟨φ,h⟩ := r
  have t := m.marks
  unfold Mark at t
  choose f e using t
  refine ⟨φ.rename f,?_⟩
  intro z p v
  rw [m.same] at v ⊢
  refine (Pattern.rename_eval _ _ _ _ _ _ _).trans ?_
  rw [←show Γ.read (π z)=Δ.read z ∘ f from funext fun i => e i z]
  exact h _ _ v

theorem Represents.congr (r : Represents Γ R)
    (e : ∀ x p, (Γ.site x).valid p → (R x p ↔ S x p)) : Represents Γ S :=
  by obtain ⟨φ,t⟩ := r;exact ⟨φ,fun _ _ h => (t _ _ h).trans (e _ _ h)⟩

theorem Represents.keep (r : Represents Γ R) (x) {p q}
    (v : (Γ.site x).valid p) (m : Stronger P p q) (h : R x p) : R x q := by
  obtain ⟨φ,k⟩ := r
  exact (k _ _ ((Γ.site x).keeps v m)).mp (((Γ.site x).canonical (Γ.read x) φ).keep _ v.1
    ((k _ _ v).mpr h) _ m)

#print axioms Represents.comp
#print axioms Represents.keep
end GapStudy.ThreeSort.Local.Obj.Engine
