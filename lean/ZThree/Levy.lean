import ZThree.Addresses

/-!
Membership formulas over the directed quotient. Bounded quantifiers
are evaluated within the given stage. Each unbounded existential
block asks for extensions of that stage within the same polarity.
The fragment here is prenex with arbitrary finite conjunctions and
negation; closure under bounded quantification across an opposite
block is a separate collection problem.
-/
namespace GapStudy.ThreeSort.Local.Obj
open OneY.PairPTO.ACA.Second Formula
open Function Space OmegaY.PTO.Gap.Thin
variable {M : Model} {D : Basis M}
    {X Y : Type} {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X}
    {S T : X → Space D} {x : X → Obj D} {P : X → Obj D → Prop}
    {r : ℕ} {b : Bool} {p : Formula} {ρ : X → ℕ → Obj D}

def Val (p : Formula) (ρ : ℕ → Obj D) :=
  p.Real (relation D) (fun _ => True) ρ (fun _ _ => False)

def Assigned (Γ : Ctx M X) (S : X → Space D) (ρ : X → ℕ → Obj D) :=
  ∀ j, Address Γ S (fun w => ρ w j)

theorem Assigned.comp (a : Assigned Γ S ρ) (m : Map Δ Γ π) : Assigned Δ (S ∘ π) (ρ ∘ π) :=
  fun i => (a i).comp m

theorem Assigned.up (a : Assigned Γ S ρ) (h : Forward Γ S T) : Assigned Γ T ρ :=
  fun i => (a i).up h

theorem Assigned.set (a : Assigned Γ S ρ) (j : ℕ) (h : Address Γ S x) :
    Assigned Γ S (fun w => update (ρ w) j (x w)) := by
  intro i
  by_cases e : i=j
  · simp only [e,update_self]
    exact h
  simp only [update_of_ne e]
  exact a i

theorem boundedEx (s : Visible Γ S) (a : Address Γ S x)
    (q : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ y, Address Δ (S ∘ π) y → Simple Δ (fun w => P (π w) (y w))) :
    Simple Γ (fun w => ∃ y, mem y (x w) ∧ P w y) := by
  refine (exHere (P:=fun w y => mem y (x w) ∧ P w y) s
    (fun _ m y h => (h.mem (s.comp m) (a.comp m)).and (q _ m y h))).congr ?_
  intro w
  exact exists_congr fun y => and_iff_right_of_imp fun h => (a.atStage w).down h.1

theorem boundedAll (s : Visible Γ S) (a : Address Γ S x)
    (q : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ y, Address Δ (S ∘ π) y → Simple Δ (fun w => P (π w) (y w))) :
    Simple Γ (fun w => ∀ y, mem y (x w) → P w y) :=
  (boundedEx (P:=fun w y => ¬P w y) s a (fun _ m y h => (q _ m y h).neg)).neg.congr
    fun _ => by simp

theorem bounded_val (k : Matrix true p) (s : Visible Γ S) (a : Assigned Γ S ρ) :
    Simple Γ (fun w => Val p (ρ w)) := by
  induction k generalizing X with
  | eq i j => exact (a i).eq (a j)
  | mem i j => exact (a i).mem s (a j)
  | neg _ ih => exact (ih s a).neg
  | both _ _ ih jh => exact (ih s a).and (jh s a)
  | exists' _ e => cases e
  | @bd q i j ne _ ih =>
    simp only [Val,bounded,bel,Formula.Real,update_self,update_of_ne ne.symm]
    refine boundedEx (P:=fun w y => Val q (update (ρ w) i y)) s (a j) ?_
    intro Y Δ π m y h
    exact ih (s.comp m) ((a.comp m).set i h)

inductive Levy : Bool → ℕ → Formula → Prop
  | base {p : Formula} (h : Matrix true p) (b : Bool) (r : ℕ) : Levy b r p
  | neg {p : Formula} {b : Bool} {r : ℕ} (h : Levy b r p) : Levy (!b) r p.neg
  | both {p q : Formula} {b : Bool} {r : ℕ} (h : Levy b r p) (k : Levy b r q) :
      Levy b r (p.and q)
  | shift {p : Formula} {b : Bool} {r : ℕ} (c : Bool) (h : Levy b r p) : Levy c (r+1) p
  | ex {p : Formula} {r : ℕ} (j : ℕ) (h : Levy false (r+1) p) : Levy false (r+1) (.ex j p)

theorem Levy.all {p : Formula} (i : ℕ) (q : Levy true (r+1) p) :
    Levy true (r+1) (.all i p) :=
  Levy.neg (Levy.ex i (Levy.neg q))

theorem translate (k : Levy b r p) (s : Visible Γ S) (a : Assigned Γ S ρ) :
    Def b r Γ (fun w => Val p (ρ w)) := by
  induction k generalizing X with
  | base h b r => exact (bounded_val h s a).toDef _ _
  | neg _ ih => exact (ih s a).neg
  | both _ _ ih jh => exact (ih s a).and (jh s a)
  | shift _ _ ih => exact (ih s a).shift _
  | @ex q _ i _ ih =>
    refine exClass (P:=fun w y => Val q (update (ρ w) i y)) s ?_
    intro Y Δ π m T t e y h
    exact ih t (((a.comp m).up e).set i h)

#print axioms bounded_val
#print axioms translate
end GapStudy.ThreeSort.Local.Obj
