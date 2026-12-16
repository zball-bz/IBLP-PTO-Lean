import ZThree.DoubleFinite
import ZThree.GoodSet
import ZThree.HighSequence

/-! The background arithmetic has the original numbers, the reals
represented in the working scope and the families available there.
For every numeric predicate the low test is fixed before choosing
parameters or stages. -/
namespace GapStudy.ThreeSort.Double
open Function Local Local.Obj Local.Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {r n j : ℕ} {P Q : Obj D → Prop} {a b t x y : Obj D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}

structure Frame (W : Scope D) where
  nums : Numerical W
  set : Obj D
  power : Power W (omegaObj D) set
  rel : ℕ → Obj D → Obj D → Prop
  test : ∀ i, LocalRelation W (rel i)
  values : ∀ k i j, rel k (natObj D i) (natObj D j) ↔ M.pred k i j

theorem chooseFrame (s : Prepared W (r+1) K) : Nonempty (Frame W) := by
  obtain ⟨b,h⟩ := s.toWorking.reals
  choose f d e using program_index s.numbers
  exact ⟨s.numbers,b,h,f,d,e⟩

namespace Frame
variable (A : Frame W)

theorem real_ext (x y : {z // mem z A.set}) (e : ∀ i, mem (natObj D i) x.val ↔
    mem (natObj D i) y.val) : x=y := by
  apply Subtype.ext
  apply extensional
  intro z
  by_cases l : mem z (omegaObj D)
  · obtain ⟨i,rfl⟩ := (numbers _).mp l
    exact e i
  exact iff_of_false (fun h => l (((A.power.2 _).mp x.property).2 _ h))
    (fun h => l (((A.power.2 _).mp y.property).2 _ h))

theorem family_ext (x y : {z // W.has z ∧ Sub z A.set}) (e : ∀ i : {z // mem z A.set},
    mem i.val x.val ↔ mem i.val y.val) : x=y := by
  apply Subtype.ext
  apply extensional
  exact fun z => ⟨fun h => (e ⟨z,x.property.2 _ h⟩).mp h,
    fun h => (e ⟨z,y.property.2 _ h⟩).mpr h⟩

noncomputable def view : Model where
  N := M.N
  R := {z // mem z A.set}
  F := {z // W.has z ∧ Sub z A.set}
  num := M.num
  real := ⟨⟨_,(A.power.2 _).mpr ⟨A.nums.omega,fun _ => id⟩⟩⟩
  fam := ⟨⟨_,A.power.1,fun _ => id⟩⟩
  pred := M.pred
  lower := fun i x => mem (natObj D i) x.val
  upper := fun x y => mem x.val y.val
  real_ext := A.real_ext _ _
  fam_ext := A.family_ext _ _

def region (t : Obj D) : A.view.F → Prop := fun z => mem z.val t

noncomputable def real (l : W.has a) (v : Sub a (omegaObj D)) : A.view.R :=
  ⟨_,(A.power.2 _).mpr ⟨l,v⟩⟩

theorem inherited {Z : M.N → Prop} (p : Arithmetic.Reals A.view Z) : Arithmetic.Reals M Z := by
  obtain ⟨x,rfl⟩ := p
  obtain ⟨Y,t⟩ := Obj.extract x.val
  exact ⟨Y,funext fun i => propext (t i)⟩

theorem sub_plain {f g : X → Obj D} (a : Mark W τ f) (b : Mark W τ g) :
    Plain W τ (fun w => Sub (f w) (g w)) :=
  Plain.each (R:=fun w z => mem z (g w)) false a (Plain.mem (Mark.snd W τ) b.fst)

end Frame
#print axioms chooseFrame
#print axioms Frame.inherited
end GapStudy.ThreeSort.Double
