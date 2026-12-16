import ZThree.RankBody

/-! One row of the gamma recursion consists of exactly the
successful pairs of a stage name and an actual condition. The
bounded check includes both containment directions.
-/
namespace GapStudy.ThreeSort.Local.Obj.Clock
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G g h b i x p y z v : Obj D} {φ : Query}
    {X : Type} {τ : Input D X} {a c d e k l : X → Obj D}

def Qualifies (W : Scope D) (K : Space D) (P G : Obj D) (φ : Query)
    (g b i z : Obj D) :=
  ∃ x, before x b ∧ ∃ p, mem p P ∧ z=pair x p ∧ Body W K P G φ g b i x p

def Row (W : Scope D) (K : Space D) (P G : Obj D) (φ : Query)
    (g b i y : Obj D) := ∀ z, mem z y ↔ Qualifies W K P G φ g b i z

theorem qual_test (H : Gauge W K P G) (φ : Query)
    (w : Mark W τ a) (t : Mark W τ c) (u : Mark W τ d) (m : Mark W τ e) :
    Delta W 1 τ (fun z => Qualifies W K P G φ (a z) (c z) (d z) (e z)) := by
  refine Delta.exPart H.rules true t ?_
  intro Y υ π n x k
  refine Delta.exPart H.rules false (Mark.const H.force.has) ?_
  intro Z ξ ρ l p r
  let j := n.trans l
  exact ((Plain.pair (j.pull m) (l.pull k) r).delta _).and H.rules
    (body_delta H φ (j.pull w) (j.pull t) (j.pull u) (l.pull k) r)

theorem row_test (H : Gauge W K P G) (φ : Query)
    (w : Mark W τ a) (t : Mark W τ c) (u : Mark W τ d) (m : Mark W τ e) :
    Delta W 1 τ (fun z => Row W K P G φ (a z) (c z) (d z) (e z)) := by
  have f : Delta W 1 τ (fun z => ∀ v, mem v (e z) →
      Qualifies W K P G φ (a z) (c z) (d z) v) := by
    refine Delta.allPart H.rules false m ?_
    intro Y υ π n v k
    exact qual_test H φ (n.pull w) (n.pull t) (n.pull u) k
  have s : Delta W 1 τ (fun z => ∀ x, before x (c z) → ∀ p, mem p P →
      Body W K P G φ (a z) (c z) (d z) x p → At (e z) x p) := by
    refine Delta.allPart H.rules true t ?_
    intro Y υ π n x k
    refine Delta.allPart H.rules false (Mark.const H.force.has) ?_
    intro Z ξ ρ l p r
    let j := n.trans l
    exact (body_delta H φ (j.pull w) (j.pull t) (j.pull u) (l.pull k) r).imp H.rules
      ((Plain.entry (j.pull m) (l.pull k) r).delta _)
  refine (f.and H.rules s).congr ?_
  intro z _
  constructor
  · rintro ⟨a,b⟩ v
    refine ⟨a _,?_⟩
    rintro ⟨x,l,p,g,rfl,h⟩
    exact b _ l _ g h
  exact fun h => ⟨fun _ => (h _).mp,fun _ d _ p t => (h _).mpr ⟨_,d,_,p,rfl,t⟩⟩

theorem Row.read (r : Row W K P G φ g b i y) :
    At y x p ↔ before x b ∧ mem p P ∧ Body W K P G φ g b i x p := by
  refine (r _).trans ⟨?_,fun ⟨h,k,t⟩ => ⟨_,h,_,k,rfl,t⟩⟩
  rintro ⟨_,h,_,k,e,l⟩
  obtain ⟨rfl,rfl⟩ := pair_injective e
  exact ⟨h,k,l⟩

theorem Row.unique (p : Row W K P G φ g b i y) (q : Row W K P G φ g b i z) : y=z :=
  extensional fun _ => (p _).trans (q _).symm

theorem row_exists (H : Gauge W K P G) (φ : Query)
    (w : W.has g) (t : W.has b) (u : W.has i) :
    ∃ y, W.has y ∧ Row W K P G φ g b i y := by
  obtain ⟨a,v,k⟩ := pred_exists t
  have d := qual_test H φ (Mark.const w) (Mark.const t) (Mark.const u) (Mark.id W)
  obtain ⟨y,h,e⟩ := H.rules.sep (d false) (Scope.product v H.force.has)
  refine ⟨_,h,fun z => (e _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x,q,p,l,rfl,_⟩
  exact (pair_mem_product _ _ _ _).mpr ⟨(k _).mpr q,l⟩

#print axioms row_test
#print axioms row_exists
end GapStudy.ThreeSort.Local.Obj.Clock
