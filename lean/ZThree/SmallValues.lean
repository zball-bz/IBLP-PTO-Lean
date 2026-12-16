import ZThree.Testing

/-!
A comparison table can be available even if there is no single
family of names for its values. Pulling the part below a chosen
value back to its own height suffices to prove internal well-foundedness.
-/
namespace GapStudy.ThreeSort.Local.Height
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {r : ℕ}
  {X : Type} {Γ : Ctx M X} {P : M.R → Prop} {V : M.R → Height B}
  {x y z : M.R}

def PointMatch (P : M.R → Prop) (V : M.R → Height B) (D : Height B) (i j : M.R) :=
  P i ∧ D.has j ∧ Eqv (V i) (D.cut j)

def Smaller (P : M.R → Prop) (V : M.R → Height B) (x y : M.R) :=
  P x ∧ P y ∧ Lt (V x) (V y)

structure Indexed (P : M.R → Prop) (V : M.R → Height B) : Prop where
  dom : Unary (M:=M) P
  sub : ∀ x, P x → B.C x
  small : Binary (M:=M) (Smaller P V)
  point : ∀ D, Binary (M:=M) (PointMatch P V D)

namespace Indexed
variable (u : Indexed P V)

theorem wf (u : Indexed P V) : InternalWF M P (Smaller P V) := by
  rintro F ⟨x,a,l⟩
  by_cases any : ∃ y, P y ∧ M.upper y F ∧ Lt (V y) (V x)
  · let H := V x
    let T := fun i => ∃ y, M.upper y F ∧ PointMatch P V H y i
    have s : Unary (M:=M) T := by
      intro X Γ i p
      refine exR ?_
      intro Y Δ π m y h
      exact (Simple.elem h (Term.const _)).and (u.point H h (m.real p))
    obtain ⟨G,g⟩ := unary_family B.low s
    obtain ⟨y,b,k,d⟩ := any
    obtain ⟨i,t,e⟩ := lt_iff_cut.mp d
    obtain ⟨j,c,b',least⟩ := H.wf G ⟨i,t,(g i).mpr ⟨y,k,b,t,e⟩⟩
    obtain ⟨z,h,p,_,q⟩ := (g j).mp b'
    refine ⟨z,p,h,?_⟩
    intro w f m n
    have lt : Lt (V w) H := m.2.2.le_trans (q.1.trans (cut_lt c).1)
    obtain ⟨a',da,eq⟩ := lt_iff_cut.mp lt
    have l := (lt_cut da c).mp (eq.2.lt_trans (m.2.2.le_trans q.1))
    exact least _ da l ((g _).mpr ⟨_,n,f,da,eq⟩)
  exact ⟨x,a,l,fun y b d k => any ⟨y,b,k,d.2.2⟩⟩

def Rep (P : M.R → Prop) (V : M.R → Height B) (x : M.R) :=
  P x ∧ ∀ y, P y → Eqv (V y) (V x) → ¬ B.earlier y x

theorem same_def (u : Indexed P V) (t : LevelCA M (r+1)) :
    Binary (M:=M) (fun a b => P a ∧ P b ∧ Eqv (V a) (V b)) := by
  intro X Γ a b p q
  refine ((u.dom p).and ((u.dom q).and ((u.small p q).neg.and (u.small q p).neg))).congr ?_
  intro x
  refine and_congr_right fun e => and_congr_right fun f => ?_
  exact ⟨fun ⟨h,k⟩ =>
    ⟨not_not.mp fun n => k ⟨f,e,(below_iff t).mp n⟩,
     not_not.mp fun n => h ⟨e,f,(below_iff t).mp n⟩⟩,
    fun p => ⟨fun h => h.2.2.2 p.2,fun h => h.2.2.2 p.1⟩⟩

theorem rep_def (u : Indexed P V) (t : LevelCA M (r+1)) : Unary (M:=M) (Rep P V) := by
  intro X Γ x a
  have q : Simple Γ (fun w => ∀ y, (P y ∧ P (x w) ∧ Eqv (V y) (V (x w))) →
      ¬B.earlier y (x w)) := by
    refine allR ?_
    intro Y Δ π m y l
    exact (u.same_def t l (m.real a)).imp (B.ord_def l (m.real a)).neg
  exact ((u.dom a).and q).congr fun w => and_congr_right fun h =>
    ⟨fun k y p l => k y ⟨p,h,l⟩,fun k y e => k y e.1 e.2.2⟩

theorem rep_exists (u : Indexed P V) (t : LevelCA M (r+1)) (a : P x) :
    ∃ y, Rep P V y ∧ Eqv (V x) (V y) := by
  let Q := fun y => P y ∧ P x ∧ Eqv (V y) (V x)
  have d : Simple (realCtx M) Q := u.same_def t (realId M) (Term.const x)
  obtain ⟨y,⟨_,⟨p,_,h⟩,n⟩,_⟩ := B.select d ⟨x,u.sub x a,a,a,Eqv.refl _⟩
  exact ⟨y,⟨p,fun z v e m => n _ (u.sub _ v) m ⟨v,a,e.trans h⟩⟩,h.symm⟩

theorem rep_unique (u : Indexed P V) (a : Rep P V x) (b : Rep P V y)
    (e : Eqv (V x) (V y)) : x=y := by
  rcases B.total (u.sub _ a.1) (u.sub _ b.1) with l|l|l
  · exact (b.2 _ a.1 e l).elim
  · exact l
  exact (a.2 _ b.1 e.symm l).elim

theorem reps (u : Indexed P V) (t : LevelCA M (r+1)) :
    ∃ D : Height B, (∀ x, D.has x ↔ Rep P V x) ∧
      ∀ x y, D.lt x y ↔ Smaller P V x y := by
  refine Height.make (u.rep_def t) u.small (fun _ h => u.sub _ h.1) ?_ ?_
  · refine ⟨fun _ _ m => Lt.irrefl _ m.2.2,
      fun _ _ _ h _ k p q => ⟨h.1,k.1,p.2.2.trans q.2.2⟩,?_⟩
    intro x y a b
    rcases trichotomy t (V x) (V y) with l|l|l
    · exact .inl ⟨a.1,b.1,l⟩
    · exact .inr (.inl (u.rep_unique a b l))
    exact .inr (.inr ⟨b.1,a.1,l⟩)
  rintro F ⟨x,a,b⟩
  obtain ⟨G,v⟩ := unary_family B.low (P:=fun i => Rep P V i ∧ M.upper i F)
    (fun h => (u.rep_def t h).and (Simple.elem h (Term.const _)))
  obtain ⟨y,_,m,s⟩ := u.wf G ⟨x,a.1,(v x).mpr ⟨a,b⟩⟩
  obtain ⟨p,l⟩ := (v y).mp m
  exact ⟨_,p,l,fun z h d k => s _ h.1 d ((v z).mpr ⟨h,k⟩)⟩

#print axioms wf
#print axioms rep_exists
#print axioms reps
end Indexed
end GapStudy.ThreeSort.Local.Height
