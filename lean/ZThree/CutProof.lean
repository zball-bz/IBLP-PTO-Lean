import ZThree.CutCode

/-! Restrict a provable presentation to a principal initial segment
by changing the domain program alone. The new number test may
have a different extension in a nonstandard model. Inclusion of
the domains is sufficient for the interpretation there. -/
namespace GapStudy.ThreeSort.Arithmetic.Primitive
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO OmegaY.PTO.Gap GapStudy.Fragments Nat.Partrec
open scoped Classical
variable {N : Type} {W : ℕ → N → N → Prop} {M : Model}
namespace Presented
variable (q : Presented) (i : ℕ)

def cut : Presented where
  domain x := q.domain x ∧ q.relation x i
  relation := q.relation
  domain_pr := q.domain_pr.and (q.relation_pr.comp Primrec.id (Primrec.const i))
  relation_pr := q.relation_pr
  domain_code := q.cutCode i
  relation_code := q.relation_code
  domain_test := q.cut_decision i
  relation_test := q.relation_test
  well := by
    letI := q.well
    let f : {x // q.domain x ∧ q.relation x i} → {x // q.domain x} :=
      fun x => ⟨x.val,x.property.1⟩
    have h : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun x : {x // q.domain x} => x.val) e)
    exact h.isWellOrder (fun x y => q.relation x.val y.val)

theorem cut_type (x : {x // q.domain x}) :
    (q.cut x.val).otp = @Ordinal.typein {x // q.domain x} (fun a b => q.relation a.val b.val)
      q.well x := by
  letI := q.well
  letI := (q.cut x.val).well
  let L := fun a b : {x // q.domain x} => q.relation a.val b.val
  let z := fun a b : {y // (q.cut x.val).domain y} => q.relation a.val b.val
  let e : z ≃r (Subrel L (L · x)) := {
    toFun := fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩
    invFun := fun a => ⟨a.val.val,a.val.property,a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  letI : IsWellOrder _ z := (q.cut x.val).well
  letI : IsWellOrder _ L := q.well
  exact e.ordinalType_congr

theorem cut_WO (b : Numeric M) (h : WO M q.declared) : WO M (q.cut i).declared := by
  letI := M.num
  let c := q.cut i
  let f : {x // Descent.inside M.pred c.declared.dom x} →
      {x // Descent.inside M.pred q.declared.dom x} := fun x => ⟨x.val,q.cut_sub i b _ x.property⟩
  constructor
  · exact {
      irrefl := fun x => h.1.irrefl (f x)
      trans := fun x y z => h.1.trans (f x) (f y) (f z)
      trichotomous := fun x y m n => Subtype.ext
        (congrArg (fun x : {x // Descent.inside M.pred q.declared.dom x} => x.val) (h.1.trichotomous (f x) (f y) m n)) }
  rintro X ⟨x,l,m⟩
  let A := setOfReal M X
  have part : Definable M.pred A (fun y => Descent.inside M.pred c.declared.dom y) :=
    Template.unary (i:=0) (Definable₂.rel M.pred A (indexOf c.domain_code) 0 0)
  have d : Reals M A := ⟨X,rfl⟩
  obtain ⟨Y,e⟩ := b.closed d (part.and (Definable.predicate M.pred A))
  have read (x) : M.lower x Y ↔ Descent.inside M.pred c.declared.dom x ∧ M.lower x X :=
    Iff.of_eq (congrFun e x)
  obtain ⟨a,_,k,t⟩ := h.2 Y ⟨x,q.cut_sub i b _ l,(read _).mpr ⟨l,m⟩⟩
  have r := (read _).mp k
  exact ⟨a,r.1,r.2,fun y g p u => t y (q.cut_sub i b _ g) p ((read y).mpr ⟨g,u⟩)⟩

#print axioms cut_type
#print axioms cut_WO
end Presented
end GapStudy.ThreeSort.Arithmetic.Primitive
