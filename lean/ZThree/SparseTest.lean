import ZThree.GuideTest

/-! The external-looking graph tests on a row guide only use
entries of that graph and its designated old parts. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}

variable {α β : Obj D} {ψ : Query} {a' b' c' : X → Obj D}

theorem single_iff : SingleOn d g ↔
    (∀ z, mem z g → ∃ x, mem x d ∧ ∃ y, before y g ∧ z=pair x y) ∧
    ∀ x, before x g → ∀ y, before y g → ∀ z, before z g → At g x y → At g x z → y=z := by
  constructor
  · intro h
    refine ⟨?_,fun _ _ _ _ _ _ => h.2 _ _ _⟩
    intro z m
    obtain ⟨x,l,y,rfl⟩ := h.1 z m
    exact ⟨x,l,y,(At.bounds m).2,rfl⟩
  rintro ⟨h,k⟩
  refine ⟨?_,fun _ _ _ p q => k _ p.bounds.1 _ p.bounds.2 _ q.bounds.2 p q⟩
  intro z m
  obtain ⟨x,l,y,_,t⟩ := h z m
  exact ⟨x,l,y,t⟩

theorem cert_SingleOn (p : Datum H τ x) (q : Datum H τ y) :
    Ground H τ (fun z => SingleOn (x z) (y z)) := by
  simp only [single_iff]
  lab_form

theorem cert_CompleteOn (p : Datum H τ x) (q : Datum H τ y) :
    Ground H τ (fun z => CompleteOn (x z) (y z)) := by
  unfold CompleteOn HasRow
  lab_form

theorem cert_Sparse (p : Datum H τ x) (q : Datum H τ y) (n : Datum H τ z) :
    Ground H τ (fun u => Sparse (x u) (y u) (z u)) := by
  unfold Sparse
  lab_form

theorem cert_Fixes (p : Datum H τ x) (q : Datum H τ y) :
    Ground H τ (fun z => Fixes (x z) (y z)) := by
  unfold Fixes
  lab_form

theorem cert_Transports (p : Datum H τ x) (q : Datum H τ y) (n : Datum H τ z) :
    Ground H τ (fun u => Transports (x u) (y u) (z u)) := by
  have k : Ground H τ (fun u => ∀ i, before i (x u) → ∀ j, before j (y u) →
      Segment i j → At (z u) j (Branch.chain j (z u))) := by lab_form
  exact Ground.cast k fun _ _ =>
    ⟨fun h i j l => h i l j,fun h i l j => h i j l⟩

theorem cert_Guide [Reports H ψ] (p : Datum H τ x) (q : Datum H τ y) (n : Datum H τ z)
    (u : Datum H τ a') (l : Datum H τ b') :
    Statement H τ (fun v θ _ w => Guide v G θ ψ (x w) (y w) (z w) (a' w) (b' w)) := by
  obtain ⟨t,e⟩ := Reports.ticket (H:=H) (ψ:=ψ)
  have h : Statement H τ (fun v θ _ w =>
      Total (y w) (a' w) ∧ v.position (y w) ∧ v.position (z w) ∧ before (y w) (z w) ∧
      before (a' w) (z w) ∧ Fixes (x w) (a' w) ∧ Transports (x w) (y w) (a' w) ∧
      Sparse (x w) (y w) (a' w) ∧ Reviews t v G θ (y w) (z w) (a' w) (b' w)) := by lab_form
  refine h.congr ?_
  intro v θ _ _ w a
  have j := review_iff (i:=b' w) (g:=a' w) (e v θ) (q.owned _ a) (n.owned _ a)
  exact ⟨fun ⟨a,b,c,d,r,s,t,u,v⟩ => ⟨a,b,c,d,r,s,t,u,(j b c r a.toSegment).mp v⟩,
    fun k => ⟨k.toTotal,k.left,k.right,k.gap,k.graph,k.fixes,k.transports,k.sparse,
      (j k.left k.right k.graph k.toSegment).mpr k.reflects⟩⟩

#print axioms cert_Guide
end GapStudy.ThreeSort.Local.Obj.Lab
