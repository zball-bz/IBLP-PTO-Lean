import Carry.BareMatrix

/-! Uniform formulas for the unbounded-family theory and one guarded
instance of bounded collection. The guard names the three parameters. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open Val.Bounded
namespace Syntax
variable {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop} {σ : ℕ → U} {n : ℕ}
def eachAx : Formula := every 0 2 (.ex 1 ask)
def commonAx : Formula := .ex 5 (every 0 2 (Thin.bounded 1 5 ask))
def collectAx : Formula := eachAx.imp commonAx

def atBlock (n : ℕ) (p : Formula) : Formula :=
  .ex 2 (.ex 3 (.ex 4 (.and (tag 5 2) (.and (tag 3 3)
    (.and (Check.numeral (n+1) 4) p)))))

theorem each_first : eachAx.firstOrder := by
  simp [eachAx,every,Thin.bounded,bel,firstOrder,ask_small.first]
theorem common_first : commonAx.firstOrder := by
  simp [commonAx,every,Thin.bounded,bel,firstOrder,ask_small.first]
theorem collect_first : collectAx.firstOrder := by
  simp [collectAx,Formula.imp,firstOrder,each_first,common_first]
theorem at_first (n : ℕ) {p : Formula} (m : p.firstOrder) : (atBlock n p).firstOrder := by
  simp [atBlock,tag,firstOrder,Check.numeral_first,m]

theorem each_real (H : HeadData V) (e : σ 2=H.height) (f : σ 3=H.carrier) :
    eachAx.Real V D σ ζ ↔ Each H (σ 4) := by
  rw [eachAx,every_real (by decide),e]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [Real]
  refine exists_congr fun p => ?_
  exact correct H (by simpa using e) (by simpa using f)

theorem common_real (H : HeadData V) (e : σ 2=H.height) (f : σ 3=H.carrier) :
    commonAx.Real V D σ ζ ↔ ∃ z, Bound H (σ 4) z := by
  rw [commonAx,Real]
  refine exists_congr fun z => ?_
  rw [every_real (by decide),update_of_ne (show 2≠(5:ℕ) by decide),e]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [Thin.bounded,Real]
  refine exists_congr fun p => and_congr Iff.rfl ?_
  exact correct H (by simpa using e) (by simpa using f)

theorem collect_real (H : HeadData V) (e : σ 2=H.height) (f : σ 3=H.carrier) :
    collectAx.Real V D σ ζ ↔ CollectAt H (σ 4) := by
  rw [collectAx,real_imp,each_real H e f,common_real H e f]
  rfl

theorem block_valid (H : HeadData V) (num : Check.NatAt V (n+1) i)
    (p : Formula) (P : U → Prop)
    (d : ∀ {σ : ℕ → U} {ζ : ℕ → U → Prop},
       σ 2=H.height → σ 3=H.carrier → (p.Real V (fun _ => True) σ ζ ↔ P (σ 4))) :
    Valid V (fun _ => True) (atBlock n p) ↔ P i := by
  have eval (σ : ℕ → U) (ζ : ℕ → U → Prop) :
      (atBlock n p).Real V (fun _ => True) σ ζ ↔ P i := by
    simp (disch := decide) only [atBlock,Real,tag,Check.numeral_real,update_self,update_of_ne]
    constructor
    · rintro ⟨a,b,k,e,f,h,g⟩
      obtain rfl := (H.nameHeight a).mp e
      obtain rfl := (H.nameA b).mp f
      obtain rfl := Check.unique H _ h num
      exact (d (by simp) (by simp)).mp g
    exact fun l => ⟨_,_,_,(H.nameHeight _).mpr rfl,(H.nameA _).mpr rfl,num,
      (d (by simp) (by simp)).mpr l⟩
  exact ⟨fun v => (eval _ _).mp (v (fun _ => H.omega) (fun _ _ => False) (fun _ => trivial)),
    fun m σ ζ _ => (eval σ ζ).mpr m⟩

theorem open_valid (M : Ground V) (n : ℕ) :
    Valid V (fun _ => True) (atBlock n eachAx) ↔ NoBound M.toHeadData (n+2) := by
  obtain ⟨R,num,_⟩ := Check.in_omega M.toHeadData (n+1)
  exact (block_valid M.toHeadData num eachAx (Each M.toHeadData)
    (each_real M.toHeadData)).trans (one_instance M num).2.1.symm

theorem add_valid (M : Ground V) (n : ℕ) :
    (Valid V (fun _ => True) (atBlock n eachAx) ∧
     Valid V (fun _ => True) (atBlock n collectAx)) ↔ Global M.toHeadData (n+2) := by
  obtain ⟨R,num,_⟩ := Check.in_omega M.toHeadData (n+1)
  rw [open_valid M n,block_valid M.toHeadData num collectAx (CollectAt M.toHeadData)
    (collect_real M.toHeadData)]
  exact (one_instance M num).2.2.symm

end Syntax
#print axioms Syntax.add_valid
end OmegaY.PTO.Gap.Thin.Bare.Reglue
