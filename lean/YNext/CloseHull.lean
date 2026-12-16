import YNext.SolveMoment

/-! Close an arbitrary boundedly defined step relation by iterating
its least admissible replies inside the model. The regularity argument
uses the listings and no-enumeration theorem of Phyrion's HullBounds.
No countable choice for the surrounding model is assumed. -/
namespace YNext.Inside.Hull
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HullClosure (Cut label Resources)
open Clock (Stage mark Ord brim)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


abbrev Gate (B : Case n) := ↥(Cut B.H)
abbrev code (B : Case n) (x : Gate B) := label x
abbrev asStage {B : Case n} (x : Gate B) : Stage B := ⟨x.val,x.property.2⟩

theorem resources (B : Case n) : Nonempty (Resources B.H B.raw) := by
  obtain ⟨s⟩ := HullCatalog.listings B.H B.M.hc B.M.vl
  letI := Canonical.numOrder B.H
  obtain ⟨p⟩ := EdgeCode.projections B.names.frame B.raw B.numbers.zero B.numbers.succ B.law B.mix
  exact ⟨s,p,B.M.no⟩

theorem high (x : Stage B) : ∃ u : Gate B, x<asStage u := by
  obtain ⟨v,k,l⟩ := (Canonical.chart B.H).lim _ (max_lt (gamma_lt B.H) x.property)
  obtain ⟨c,e⟩ := max_lt_iff.mp l
  exact ⟨⟨v,c,k⟩,e⟩

theorem lub (b : B.N→Gate B) (w : HullClosure.Known B.H {nat} b) :
    ∃ δ : Gate B, ∀ x : Stage B, x<asStage δ ↔ ∃ j, x<asStage (b j) := by
  obtain ⟨C⟩ := resources B
  obtain ⟨v,l⟩ := HullClosure.boundOfListed C.lists C.projections B.raw C.no w
  let Γ : Set (Gate B→B.U) := {code B}
  have a : Term Γ (code B) := .inl rfl
  obtain ⟨u,k⟩ := HullClosure.cuts B.H
  let R := fun z : Gate B => ∀ j, b j ≤ z
  have d : Def B.V Γ R := by
    have e : HullClosure.Known B.H (up Γ nat) (fun z => b z.2) :=
      w.comp Prod.snd (by
        intro t h;change t=nat at h
        rw [h];exact Term.snd _ _)
    refine Def.all (S:=fun z : Gate B × B.N => b z.2≤z.1) ?_ (numbers B.H)
    refine Eval.bind e k (S:=fun y => y.2≤y.1.1) ?_
    exact HullClosure.cut_le (f:=Prod.snd) (g:=Prod.fst ∘ Prod.fst)
      (Term.snd _ _) ((a.fst _).fst _)
  obtain ⟨δ,t,g⟩ := HullClosure.least_cut d ⟨v,l⟩
  refine ⟨δ,fun x => ⟨?_,?_⟩⟩
  · intro p
    by_contra! j
    by_cases c : γ B.H < x.val
    · exact (g ⟨x.val,c,x.property⟩ (fun i => j i)).not_gt p
    exact (j B.raw.zero).not_gt
      ((le_of_not_gt c).trans_lt (b B.raw.zero).property.1)
  rintro ⟨j,k⟩
  exact k.trans_le (show asStage (b j)≤asStage δ from t j)

def Small (B : Case n) (Q : Gate B→Gate B→Prop) :=
  Def B.V (up {code B} (code B)) (fun z => Q z.1 z.2)

theorem close (Q : Gate B→Gate B→Prop) (small : Small B Q)
    (total : ∀ u, ∃ v, Q u v) (x : Stage B) :
    ∃ δ : Gate B, x<asStage δ ∧
      ∀ y : Stage B, y<asStage δ → ∃ u v, y<asStage u ∧ v≤δ ∧ Q u v := by
  obtain ⟨s,b⟩ := high x
  obtain ⟨f,w,p⟩ := HullClosure.select_cut Q small total
  letI := Canonical.numOrder B.H
  obtain ⟨h,t,g,m⟩ := HullClosure.iterate B.names.frame B.numbers s f w
  obtain ⟨δ,l⟩ := lub h t
  have start := (l x).mpr ⟨B.raw.zero,by rw [g];exact b⟩
  refine ⟨δ,start,?_⟩
  intro y z
  obtain ⟨i,e⟩ := (l y).mp z
  refine ⟨h i,h (B.raw.S i),e,?_,by rw [m];exact p _⟩
  exact le_of_not_gt fun a => lt_irrefl _ ((l (asStage δ)).mpr ⟨_,a⟩)

#print axioms resources
#print axioms close
end
end YNext.Inside.Hull
