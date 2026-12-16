import GapNext.FiniteProductSyntax

/-! The Boolean operations and projection are also fixed first-order sentences. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables.Syntax
variable {σ : ℕ → U} {ζ : ℕ → U → Prop} {D : (U → Prop) → Prop}

def testAx (r : Formula) : Formula :=
  .all 0 (.all 1 (.all 2 (.all 3 (.ex 4 (.all 5 (iffF (bel 5 4)
    (.and (bel 5 0) (Thin.bounded 6 1 (Thin.bounded 7 1
      (.and (Graph.entry 2 5 6) (.and (Graph.entry 3 5 7) r)))))))))))

def equal := testAx (.eq 6 7)
def belongs := testAx (bel 6 7)
def proj : Formula :=
  .all 0 (.all 1 (.all 2 (.ex 3 (.all 4 (iffF (bel 4 3)
    (.and (bel 4 0) (Thin.bounded 5 1 (Graph.entry 2 4 5))))))))

def minus : Formula :=
  .all 0 (.all 1 (.ex 2 (.all 3 (iffF (bel 3 2) (.and (bel 3 0) (.neg (bel 3 1)))))))
def meet : Formula :=
  .all 0 (.all 1 (.ex 2 (.all 3 (iffF (bel 3 2) (.and (bel 3 0) (bel 3 1))))))
def cover : Formula :=
  .all 0 (.all 1 (.ex 2 (.and (transSet 2) (.and (bel 0 2) (bel 1 2)))))

def finiteAx := beginAx.and (equal.and (belongs.and (proj.and (minus.and (meet.and cover)))))

theorem algebra_first : finiteAx.firstOrder := by
  simp [finiteAx,first,equal,belongs,testAx,proj,minus,meet,cover,transSet,firstOrder,
    Formula.all,Formula.imp,iffF,bel,Thin.bounded,Graph.entry_first]

theorem equal_real : equal.Real V D σ ζ ↔ ∀ a b f g, Filter V a (Test V Eq b f g) := by
  simp (disch := decide) only [equal,testAx,Filter,Test,real_all,Real,real_iffF,bel,Mem,
    Thin.bounded,Graph.entry_real,update_self,update_of_ne]

theorem mem_real : belongs.Real V D σ ζ ↔ ∀ a b f g, Filter V a (Test V (Mem V) b f g) := by
  simp (disch := decide) only [belongs,testAx,Filter,Test,real_all,Real,real_iffF,bel,Mem,
    Thin.bounded,Graph.entry_real,update_self,update_of_ne]

theorem proj_real : proj.Real V D σ ζ ↔
    ∀ a b f, Filter V a (fun x => ∃ y, Mem V y b ∧ Graph.Entry V f x y) := by
  simp (disch := decide) only [proj,Filter,real_all,Real,real_iffF,bel,Mem,
    Thin.bounded,Graph.entry_real,update_self,update_of_ne]

theorem minus_real : minus.Real V D σ ζ ↔ ∀ a b, Filter V a (fun x => ¬ Mem V x b) := by
  simp (disch := decide) only [minus,Filter,real_all,Real,real_iffF,bel,Mem,update_self,update_of_ne]

theorem meet_real : meet.Real V D σ ζ ↔ ∀ a b, Filter V a (fun x => Mem V x b) := by
  simp (disch := decide) only [meet,Filter,real_all,Real,real_iffF,bel,Mem,update_self,update_of_ne]

theorem cover_real : cover.Real V D σ ζ ↔
    ∀ x y, ∃ b, Head.Trans V b ∧ Mem V x b ∧ Mem V y b := by
  simp (disch := decide) only [cover,real_all,Real,bel,Mem,Head.trans_real,update_self,update_of_ne]

theorem finite_real : finiteAx.Real V D σ ζ ↔ Algebra V := by
  simp only [finiteAx,beginAx,Real,couple_real,cross_real,identity_real,const_real,push_real,last_real,
    equal_real,mem_real,proj_real,minus_real,meet_real,cover_real]
  exact ⟨fun ⟨⟨a,b,c,d,e,f⟩,g,h,i,j,k,l⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩,
    fun h => ⟨⟨h.couple,h.cross,h.identity,h.const,h.push,h.last⟩,
      h.equal,h.belongs,h.proj,h.minus,h.meet,h.cover⟩⟩

#print axioms finite_real
end Tables.Syntax
end GapStudy.GapNext.Ceiling
