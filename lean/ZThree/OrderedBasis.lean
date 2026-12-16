import ZThree.ClassBound

/-!
Putting the ordinal instruction first causes the new ordinal to be
the first new object at every stage. Thus one relation, the production
order, suffices to recover all earlier universes.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
open Function Space Program Production Ledger
variable {M : Model} {D : Basis M} {S : Space D}
    {B : Alphabet M} {V : View M} {p : List Clause}

class OrderedBasis (D : Basis M) : Prop extends Adequate D where
  first : ∃ q, D.ops=Clause.ordinals :: q

def ordered (B : Alphabet M) (t : LevelCA M 1) : Basis M :=
  ⟨B,t,Clause.ordinals :: Clause.basis⟩

instance (B : Alphabet M) (t : LevelCA M 1) : OrderedBasis (ordered B t) where
  basis := fun _ h => List.mem_cons_of_mem _ h
  first := ⟨_,rfl⟩

namespace Program

theorem first_request (d : View.Defined V) (s : View.Good B V) (p : List Clause) :
    ∃ a b, (run B p V).has (label B B.zero a b) ∧
      ∀ z, (run B p V).has z → ¬ (run B p V).lt z (label B B.zero a b) := by
  obtain ⟨a,k⟩ := Axis.args B V
  have h := (legal (B:=B) (S:=V) (i:=B.zero) p).mpr ⟨k,k⟩
  obtain ⟨F,t⟩ := unary_family (M:=M) B.low (P:=fun _ => True) (fun _ => Simple.top _)
  obtain ⟨z,v,_,m⟩ := (ready B p d s).wf F ⟨_,h,(t _).mpr trivial⟩
  obtain ⟨i,x,y,rfl,l⟩ := unfold_label v
  have n : i=B.zero := by
    refine B.ar.linear.trichotomous _ _ (B.ar.zero _) ?_
    exact fun g => m _ ((legal _).mpr l) ((order _).mpr (.inl g)) ((t _).mpr trivial)
  subst i
  exact ⟨x,y,v,fun _ g e => m _ g e ((t _).mpr trivial)⟩

theorem fire_first [OrderedBasis D] (V : View M) (x y z : M.R) :
    fire D.B D.ops D.B.zero V x y z ↔ Clause.ordinals.query V x y z := by
  obtain ⟨q,e⟩ := OrderedBasis.first (D:=D)
  rw [e]
  simp [fire,Ground.succ,Ground.zero,D.B.ar.succ_ne]

theorem ord_query (V : View M) (x y z u v : M.R) :
    Clause.ordinals.query V x y z ↔ Clause.ordinals.query V u v z := by
  simp (disch:=omega) only [Clause.query,Clause.ordinals,Clause.ordinal,Clause.trans,
    Clause.eval_all,Clause.eval_imp,Clause.eval,update_self,update_of_ne,Clause.args,
    if_true]

theorem ord_image (a b : M.R) (j : S.Label) :
    Clause.ordinals.query S.old a b (move S.le_next j).val ↔ Obj.Ordinal (Obj.place S j) := by
  let y := (move S.le_next j).val
  rw [ord_query _ _ _ _ y y]
  refine Iff.trans ?_ ((Obj.read_values Clause.ordinals j j j).trans
    (Obj.on_ordinal (σ:=Obj.values (Obj.place S j) (Obj.place S j) (Obj.place S j))
      0 ⟨j,rfl⟩))
  apply Iff.symm
  apply Clause.transfer _ S.first_map
  intro i
  simpa only [Clause.args,ite_self,y] using mapped S.le_next j

end Program
#print axioms Program.first_request
#print axioms Program.ord_image
end GapStudy.ThreeSort.Local
