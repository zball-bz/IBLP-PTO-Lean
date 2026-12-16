import Weak.Join
import TR.Tail

/-! The quantified logic behind the extra final slot. All records,
local simulations of trials, and the interpretation of a record as
a real iBLP diagram are kept as explicit data. We prove the global
simulation given the three types of local step, and the well-founded
induction on physical suffixes. -/
namespace IBLP.Shift.Weak.Last
open Relation
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

def Safe (trial : X → X → Prop) (good : X → Prop) (x : X) :=
  ∀ z, ReflTransGen trial x z → good z

theorem hold {r : X → X → Prop} {g : X → Prop} {x y : X}
    (h : Safe r g x) (t : r x y) : Safe r g y :=
  fun _ a => h _ (.head t a)

-- No single choice of a trace is fixed. Each possible low step,
-- including its chosen witness, must be allowed in the simulation.
theorem pull {r : X → X → Prop} {s : Y → Y → Prop}
    {g : X → Prop} {h : Y → Prop} {x : X} {y : Y}
    (matchAt : X → Y → Prop)
    (agree : ∀ a b, matchAt a b → h b → g a)
    (move : ∀ a b c, matchAt a b → r a c → ∃ d, s b d ∧ matchAt c d)
    (initial : matchAt x y) (top : Safe s h y) : Safe r g x := by
  intro z p
  have go : ∃ u, ReflTransGen s y u ∧ matchAt z u := by
    induction p with
    | refl => exact ⟨_,.refl,initial⟩
    | tail _ l ih =>
      obtain ⟨b,i,j⟩ := ih
      obtain ⟨d,k,e⟩ := move _ _ _ j l
      exact ⟨_,.tail i k,e⟩
  obtain ⟨u,t,f⟩ := go
  exact agree _ _ f (top _ t)

-- In a pair step at its second member, the supply ends at the
-- first member. Its own safety problem is a *single* endpoint one.
theorem pair {r s : X → X → Prop} {g : X → Prop} {x y : X}
    {r₀ s₀ : Y → Y → Prop} {g₀ : Y → Prop}
    (pairAt : X → X → Prop) (singleAt : Y → Y → Prop)
    (same : ∀ a b, pairAt a b → g b → g a)
    (same₀ : ∀ a b, singleAt a b → g₀ b → g₀ a)
    (singleStep : ∀ a b c, singleAt a b → r₀ a c → ∃ d, s₀ b d ∧ singleAt c d)
    (steps : ∀ a b c, pairAt a b → r a c →
      (∃ d, s b d ∧ pairAt c d) ∨
      (∃ u v, singleAt u v ∧ Safe s₀ g₀ v ∧ (Safe r₀ g₀ u → ∃ d, s b d ∧ pairAt c d)))
    (initial : pairAt x y) (top : Safe s g y) : Safe r g x := by
  refine pull pairAt same ?_ initial top
  intro a b c t e
  rcases steps _ _ _ t e with ok|⟨u,v,z,sv,act⟩
  · exact ok
  exact act (pull singleAt same₀ singleStep z sv)

-- The finite choice of a bound is made afresh after every block.
-- Every original trial starts at origin, even when the *supply*
-- comes from a later physical table.
theorem long {r : X → X → Prop} {g : X → Prop} {origin : X}
    (frame : ℕ → X → Prop) (supply : X → Y → Prop)
    (usable : ℕ → X → Y → Prop)
    (finite : ∀ i u, frame i u → ∃ d : ℕ, ∀ e≥d, ∃ v, usable e u v)
    (promote : ∀ i u e v, frame i u → Safe r g u → usable e u v → supply u v)
    (paste : ∀ i u v, frame i u → supply u v → ∃ w, r origin w ∧ frame (i+1) w)
    (empty : frame 0 origin) (base : Safe r g origin) (m : ℕ) :
    ∃ w, frame m w ∧ Safe r g w ∧ g w := by
  induction m with
  | zero => exact ⟨_,empty,base,base _ .refl⟩
  | succ i ih =>
    obtain ⟨u,fu,hu,_⟩ := ih
    obtain ⟨d,bd⟩ := finite _ _ fu
    obtain ⟨v,av⟩ := bd d le_rfl
    obtain ⟨w,t,p⟩ := paste _ _ _ fu (promote _ _ _ _ fu hu av)
    exact ⟨w,p,hold base t,base _ (.single t)⟩

-- The two changes of the suffix list are *concrete* diagram actions.
-- A copied block can be repeated any finite number of times.
inductive Smaller : List Diagram → List Diagram → Prop
  | pop (P : List Diagram) : Smaller P (P++[[]])
  | down (P : List Diagram) {T : Diagram} (p : Path IBLP.D T) (ne : T≠[]) (m k : ℕ) :
      Smaller (P++List.replicate m (op T k)) (P++[T])

theorem well_founded : WellFounded Smaller := by
  refine (InvImage.wf TR.mass Ordinal.lt_wf).mono ?_
  intro a b h
  cases h with
  | pop => exact TR.mass_pop _
  | down P p ne m k => exact TR.mass_down P p ne k m

-- Working over the same list for an arbitrary number of trials
-- is separate from calling the induction hypothesis on a smaller one.
theorem transport_list (r : X → X → Prop) (g : X → Prop)
    (hasForm : List Diagram → X → Prop)
    (preserve : ∀ L a b, hasForm L a → r a b → hasForm L b)
    (single : ∀ L, (∀ K, Smaller K L → ∀ y, hasForm K y → Safe r g y) →
                   ∀ x, hasForm L x → g x) :
    ∀ L x, hasForm L x → Safe r g x := by
  intro L
  induction L using well_founded.induction with
  | h L ih =>
    intro x hx y t
    apply single _ ih
    induction t with
    | refl => exact hx
    | tail _ step prev => exact preserve _ _ _ prev step

#print axioms pull
#print axioms pair
#print axioms long
#print axioms well_founded
#print axioms transport_list
end IBLP.Shift.Weak.Last
