import StrongUpper.OldCompare

/-! A single set, obtained by old separation using all correct
partial answers, works up to every old ordinal. The collection of
all candidate partial answers itself need never be a set. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}
variable {R : Table B m} {F : Script B m} {f : EarlierRows B m}
    {p : Expr B m} {q s : Stage B} {g : B.O}

def CompleteRow (c : B.O) (f : EarlierRows B m) (i : Fin m) (p : Expr B m) (g : B.O) :=
  ∀ z, Domain g z ↔ Domain c z ∧ finalRow c f i p z

theorem CompleteRow.at_key (w : CompleteRow c f i p g) (l : Domain c (key q a)) :
    Domain g (key q a) ↔ current c f i p (accumulated c f i p) q a := by
  refine (w _).trans ((and_iff_right l).trans ?_)
  refine ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
  rintro ⟨t,x,e,b⟩
  obtain ⟨rfl,rfl⟩ := key_eq e
  exact b

theorem Part.canonical (a : Part c f i p g q) (d : External R)
    (b : CorrectAt c f i p R) (e : Previous c f i R) :
    Echo c R i (accumulated c f i p) q := by
  intro x h
  refine ⟨?_,fun v => ⟨q,x,rfl,g,a,(a.correct d b e le_rfl x h).mpr v⟩⟩
  rintro ⟨t,y,k,u,l,r⟩
  obtain ⟨rfl,rfl⟩ := key_eq k
  exact (l.correct d b e le_rfl _ h).mp r

theorem CompleteRow.certified (w : CompleteRow c f i p g) (d : External R)
    (b : CorrectAt c f i p R) (e : Previous c f i R) :
    ∀ t, Part c f i p g t := by
  refine stage_induct _ (fun _ _ _ _ h => Part.test _ _ _ _ (object_const _) h) ?_
  intro t ih q l x u
  have v : ∀ s, s<q → Part c f i p g s := fun s z => ih s (z.trans_le l)
  have h := next_correct b e (P:=accumulated c f i p)
    (fun s z => (v s z).canonical d b e) u
  have k := next_correct b e (P:=Domain g) (fun s z => (v s z).correct d b e le_rfl) u
  exact (w.at_key u).trans (h.trans k.symm)

def Recovers (c : B.O) (R : Table B m) (i : Fin m) (g : B.O) :=
  ∀ z, Domain c z → (Domain g z ↔ R i z)

theorem one_row (d : Runs F R) (l : Hull B c) (e : Previous c f i R)
    (h : Reflect (clip R i) (F i) c) : ∃ g, Recovers c R i g := by
  obtain ⟨g,k⟩ := (finalRow_def c f i (F i)).separate c
  have z : CompleteRow c f i (F i) g := k
  have r := CorrectAt.of_reflect (f:=f) d l h
  have b := z.certified d.outer r e
  refine ⟨g,?_⟩
  intro x m
  by_cases w : ∃ t y, key t y=x
  · obtain ⟨t,y,rfl⟩ := w
    exact (b t).correct d.outer r e le_rfl _ m
  exact iff_of_false (fun v => w (let ⟨t,y,p,_⟩ := ((k _).mp v).2; ⟨t,y,p⟩))
    (fun v => w (d.valid _ _ v))

theorem all_rows (d : Runs F R) (h : Hull B c)
    (w : ∀ i, Reflect (clip R i) (F i) c) :
    ∃ f : EarlierRows B m, ∀ i, Recovers c R i (f i) := by
  have v (i : Fin m) : ∃ g, Recovers c R i g := by
    induction i using (wellFounded_lt (α:=Fin m)).induction with
    | h i ih =>
      have a (j : Fin m) : ∃ g, j < i → Recovers c R j g := by
        by_cases u : j < i
        · obtain ⟨g,r⟩ := ih j u
          exact ⟨g,fun _ => r⟩
        exact ⟨c,fun v => (u v).elim⟩
      choose f e using a
      exact one_row d h (f:=f) (fun j v => e j v) (w i)
  exact Classical.axiomOfChoice v

#print axioms CompleteRow.certified
#print axioms all_rows
end
end GapStudy.GapNext.StrongUpper
