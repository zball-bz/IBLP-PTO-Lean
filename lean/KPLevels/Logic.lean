import KPLevels.Bare
import OneYTruth.Gap.OldLogic

/-! Converting between the closure under logical operations used
by KP.induction and actual finite formulas of the same pure
membership language. Renaming is the upstream pure renaming
lemma, used before adjoining each new variable. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula EdgeCode

def Encoded (V : Relation U) (Γ : Set (X → U)) (P : X → Prop) :=
  ∃ p, Matrix false p ∧ ∃ e : ℕ → X → U, (∀ i, Term Γ (e i)) ∧
    ∀x, Sat V p (fun i => e i x) ↔ P x

namespace Encoded

theorem negate (h : Encoded V Γ P) : Encoded V Γ (fun x => ¬P x) := by
  obtain ⟨p,m,e,k,r⟩ := h
  exact ⟨_,.neg m,e,k,fun _ => not_congr (r _)⟩

theorem conj (h : Encoded V Γ P) (l : Encoded V Γ Q) :
    Encoded V Γ (fun x => P x ∧ Q x) := by
  obtain ⟨p,m,e,k,r⟩ := h
  obtain ⟨q,n,f,j,t⟩ := l
  obtain ⟨p',m',_,u⟩ := HeadClock.OldDef.renameOld m (fun i => 2*i) (2*width p+1)
    (fun i h => by have := BoundedDef.free_lt h;omega)
  obtain ⟨q',n',_,v⟩ := HeadClock.OldDef.renameOld n (fun i => 2*i+1) (2*width q+2)
    (fun i h => by have := BoundedDef.free_lt h;omega)
  let a := fun i => if i%2=0 then e (i/2) else f (i/2)
  refine ⟨_,.both m' n',a,?_,fun x => and_congr ((u _).trans ?_) ((v _).trans ?_)⟩
  · intro i
    unfold a;split
    · exact k _
    exact j _
  · convert r x using 1
    apply Iff.of_eq;congr 1;funext i
    simp (disch:=omega) only [comp_apply,a,if_pos,show 2*i/2=i by omega]
  convert t x using 1
  apply Iff.of_eq;congr 1;funext i
  simp (disch:=omega) only [comp_apply,a,if_neg,show (2*i+1)/2=i by omega]

theorem some [Nonempty U] {P : X × U → Prop} (l : Encoded V (up Γ id) P) :
    Encoded V Γ (fun x => ∃ y, P (x,y)) := by
  classical
  obtain ⟨p,m,e,k,r⟩ := l
  choose g t using fun i => (k i).split (Classical.arbitrary U)
  let d := fun i => if e i=Prod.snd then 0 else i+1
  obtain ⟨q,n,_,v⟩ := HeadClock.OldDef.renameOld m d (width p+2) (by
    intro i h
    have := BoundedDef.free_lt h
    unfold d;split <;> omega)
  let env := fun i => g (i-1)
  refine ⟨.ex 0 q,.exists' _ rfl n,env,fun i =>
    (t _).elim And.left And.left,fun x => exists_congr fun y => ?_⟩
  have same : update (fun i => env i x) 0 y ∘ d = (fun i => e i (x,y)) := by
    funext i
    simp only [comp_apply,d]
    split
    · next h => simp [h]
    next h =>
      have a := ((t i).resolve_right fun b => h b.2).2
      simp [env,a]
  exact (v (V:=V) _).trans (by rw [same];exact r _)

end Encoded

theorem FO.encoded [Nonempty U] (q : FO V Γ P) : Encoded V Γ P := by
  induction q with
  | small d =>
    obtain ⟨p,m,t⟩ := d
    exact ⟨p,HeadBackground.weaken m,t⟩
  | neg _ h => exact h.negate
  | both _ _ h j => exact h.conj j
  | some _ h => exact h.some

theorem apply_fo [Nonempty U] {q : Formula} (m : Matrix false q) {σ : ℕ → X → U}
    (e : ∀i, Term Γ (σ i)) : FO V Γ (fun z => Sat V q (fun i => σ i z)) := by
  induction m generalizing X with
  | eq i j => exact .small (Def.eq (e i) (e j))
  | mem i j => exact .small (Def.mem (e i) (e j))
  | neg _ ih => exact .neg (ih e)
  | both _ _ ih jh => exact .both (ih e) (jh e)
  | @exists' p i _ _ ih =>
    have d : FO V Γ (fun z => ∃t, Sat V p (update (fun i => σ i z) i t)) := by
      apply foSome
      apply ih (σ:=fun j (z : X × U) => update (fun l => σ l z.1) i z.2 j)
      intro j
      by_cases h : j=i
      · subst j;simp only [update_self];exact .snd _ _
      simp only [update_of_ne h];exact (e _).fst _
    exact d
  | @bd p i j _ _ ih =>
    change FO V Γ (fun z => ∃t, Sat V ((bel i j).and p) (update (fun i => σ i z) i t))
    apply foSome
    let τ := fun k (z : X × U) => update (fun l => σ l z.1) i z.2 k
    have f (k) : Term (up Γ id) (τ k) := by
      by_cases h : k=i
      · subst k;simp only [τ,update_self];exact .snd _ _
      simp only [τ,update_of_ne h];exact (e _).fst _
    exact .both (.small (Def.mem (f i) (f j))) (ih f)

#print axioms FO.encoded
#print axioms apply_fo
end
end GapStudy.Separation
