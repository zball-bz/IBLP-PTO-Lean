/-
Adapted from OneYTruth/BareGap/SlotRead.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WSlotPlan

/-! Bounded definability of the cut and the first missing partial history. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Limit H} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open BoundedDef
theorem least_slot {Q : Slot H k b → Prop}
    (defn : ∀ {Y : Type} {Γ : Set (Y → U)} (i : Y → Slot H k b),
      Input H Γ (fun y => (i y).val) → Def V Γ (fun y => Q (i y)))
    (non : ∃ i, Q i) : ∃ i, Q i ∧ ∀ j, j < i → ¬Q j := by
  let R := fun i : Index H k => ∃ h : Live H b i, Q ⟨i,h⟩
  have d : Readable H k R := by
    intro X Γ i l r
    let P := fun x => Live H b (i x)
    let j : Subtype P → Slot H k b := fun x => ⟨i x.val,x.property⟩
    exact guarded (readable H b k i l r) (defn j ⟨l.pull _,fun u => (r u).pull _⟩)
  obtain ⟨i,p⟩ := non
  obtain ⟨j,⟨a,t⟩,s⟩ := least_address d ⟨i.val,i.property,p⟩
  exact ⟨⟨_,a⟩,t,fun y l u => s y.val l ⟨y.property,u⟩⟩

namespace Model
variable {C : Coding H P} (M : Model H b S P) {Y Z : Type} {Δ : Set (Z → U)}
theorem level_query (q : HeadClock.Model.Query S C) {i : Z → Slot H k b} (h : Input H Δ (fun z => (i z).val)) :
    C.Computed Δ (fun z => M.level (i z)) :=
  Coding.Computed.of_members M.head ((q (fun z => (i z).val) h).congr fun _ => (M.level_show _ _).symm)

theorem ord_query (q : HeadClock.Model.Query S C) {i : Z → Slot H k b} (h : Input H Δ (fun z => (i z).val)) :
    C.Computed Δ (fun z => M.idx (i z)) :=
  Coding.Computed.of_members M.head (((Coding.Computed.new C Δ).mem
    ((M.level_query q h).fst _)).and (Coding.Computed.new C Δ).ord |>.congr
      fun z => (M.trace (i z.1) _).symm)


set_option maxHeartbeats 500000 in
theorem budget (q : HeadClock.Model.Query S C) {Γ : Set (Y → U)}
    {i : Y → Slot H k b} (h : Input H Γ (fun y => (i y).val)) :
    C.Computed Γ (fun y => M.level (i y).high) := by
  classical
  let f := fun j : Index H k => if e : Live H b j then M.level ⟨j,e⟩ else M.head.carrier
  have fn : ∀ {Z : Type} {Θ : Set (Z → U)} (j : Z → Index H k), Input H Θ j →
      C.Computed Θ (fun x => f (j x)) := by
    intro Z Θ j t
    let A := fun x => Live H b (j x)
    have test := readable H b k j t.first t.rest
    let old := fun v : Old V => v.val
    let E := up Θ old
    let P := fun x : Z × Old V => A x.1
    let s : Subtype P → Slot H k b := fun x => ⟨j x.val.1,x.property⟩
    have v : Input H (Pull E (Subtype.val : Subtype P → _)) (fun x => (s x).val) :=
      (t.fst old).comp _ (Map.pull _ _)
    have z := M.level_query (i:=s) q v
    have a := Coding.Computed.raw (a:=fun x : Subtype P => x.val.2) C ((Term.snd Θ old).pull _)
    have live : Def V E (fun x => ∃ h : Live H b (j x.1), M.level ⟨j x.1,h⟩ = C.read x.2) :=
      guarded (test.fst old) (z.eq a)
    have off : Def V E (fun x => ¬A x.1 ∧ M.head.carrier = C.read x.2) :=
      (test.fst old).neg.and (Coding.Computed.const C M.head.carrier)
    refine (live.or off).congr fun x => ?_
    by_cases a : Live H b (j x.1) <;> simp [A,f,a]
  have d := h.budget (C:=C) (f:=f) fn
  refine Def.congr d ?_
  intro x
  dsimp only
  rw [show f (finish H (i x.1).val) = M.level (i x.1).high from dif_pos (i x.1).property.high]

theorem available (q : HeadClock.Model.Query S C) (r : M.NextRows)
    (i : Slot H k b) : M.Has i := by
  by_contra n
  have d : ∀ {Y : Type} {Γ : Set (Y → U)} (i : Y → Slot H k b),
      Input H Γ (fun y => (i y).val) → Def V Γ (fun y => ¬ M.Has (i y)) := by
    intro Y Γ i h
    exact ((M.budget q h).has (M.ord_query q h) (M.level_query q h)).neg
  obtain ⟨j,u,v⟩ := least_slot (Q := fun i => ¬M.Has i) d ⟨i,n⟩
  exact u (M.step r j fun l p => not_not.mp (v l p))

#print axioms available
end Model

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

