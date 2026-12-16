import KPLevels.Satisfaction

/-! The set Def(A) as an image of legal pairs of formula codes
and parameter lists. Both the application test and the subset
computation are bounded by fixed sets. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse Truth

def legalEnv (a d f p : U) (i : ℕ) :=
  if i=8 then a else if i=9 then d else if i=12 then f else p

def CanUse (V : Relation U) (c a d f p : U) :=
  InFrame V c (Levels.legal Truth.checks) (legalEnv a d f p)

theorem check_CanUse (u : Term Γ f0) (v : Term Γ f1)
    (w : Term Γ f2) (t : Term Γ f3) (s : Term Γ f4) :
    Def V Γ (fun z => CanUse V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z)) := by
  apply frame_def _ u (σ:=fun j x => legalEnv (f1 x) (f2 x) (f3 x) (f4 x) j)
  intro j
  by_cases a : j=8
  · subst j;exact v
  by_cases b : j=9
  · subst j;exact w
  by_cases c : j=12
  · subst j;exact t
  simp only [legalEnv,a,b,c,if_false];exact s

def Query (V : Relation U) (c a d z : U) :=
  ∃f, Mem V f c ∧ ∃p, Mem V p d ∧ Graph.Pair V z f p ∧ CanUse V c a d f p

def CorrectSubset (V : Relation U) (c a d t f p x : U) :=
  Sub V x a ∧ ∀ y, Mem V y a → (Mem V y x ↔ ∃q, Mem V q d ∧
    TestAppend V c p y q ∧ Graph.Entry V t f q)

def ValueAt (V : Relation U) (c a d t z x : U) :=
  ∃f, Mem V f c ∧ ∃p, Mem V p d ∧ Graph.Pair V z f p ∧ CorrectSubset V c a d t f p x

theorem check_CorrectSubset [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1)
    (a2 : Term Γ f2) (a3 : Term Γ f3) (a4 : Term Γ f4) (a5 : Term Γ f5) (a6 : Term Γ f6) :
    Def V Γ (fun z => CorrectSubset V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z) (f6 z)) := by
  unfold CorrectSubset;kp_form

theorem KP.answer (M : KP V) [Nonempty U] (c a d t f p : U) :
    ∃x, CorrectSubset V c a d t f p x := by
  let P := fun y => ∃q, Mem V q d ∧ TestAppend V c p y q ∧ Graph.Entry V t f q
  obtain ⟨x,e⟩ := M.separate a (P:=P) (by unfold P;kp_form)
  exact ⟨x,fun _ m => ((e _).mp m).1,fun _ l => (e _).trans (and_iff_right l)⟩

theorem CorrectSubset.unique (m : CorrectSubset V c a d t f p x)
    (q : CorrectSubset V c a d t f p y) (M : KP V) : x=y :=
  M.facts.ext _ _ fun _ =>
    ⟨fun k => (q.2 _ (m.1 _ k)).mpr ((m.2 _ (m.1 _ k)).mp k),
      fun k => (m.2 _ (q.1 _ k)).mpr ((q.2 _ (q.1 _ k)).mp k)⟩

namespace Core
variable (H : Core V)
include H

theorem can_use (s : SafeHull V c) (wc : Mem V H.omega c) (ac : Mem V a c)
    (dc : Mem V d c) (fc : Mem V f c) (pc : Mem V p c) :
    CanUse V c a d f p ↔ Levels.Legal V (tests V) a d f p := by
  let A : Inside V c := ⟨a,ac⟩
  let D : Inside V c := ⟨d,dc⟩
  let F : Inside V c := ⟨f,fc⟩
  let P : Inside V c := ⟨p,pc⟩
  let σ := legalEnv A D F P
  have e : (fun i => (σ i).val) = legalEnv a d f p := by
    funext i;unfold σ legalEnv;split_ifs <;> rfl
  unfold CanUse;rw [←e]
  have small : Matrix false (Levels.legal checks) := .both (.mem _ _) checks.paramsPure
  exact (in_frame _ small σ).trans
    (((checked _).legal_real (σ:=σ)).trans ((H.asWindow s wc).legal_absolute A D F P))

theorem answer_iff (s : SafeHull V c) (wc : Mem V H.omega c) (ac : Mem V a c)
    (dc : Mem V d c) (pd : Mem V p d) :
    CorrectSubset V c a d t f p x ↔ Levels.Defines V (tests V) a d t f p x := by
  have q (y) (m : Mem V y a) : (∃u, Mem V u d ∧ TestAppend V c p y u ∧ Graph.Entry V t f u) ↔
      ∃u, Mem V u d ∧ Val.Append V p y u ∧ Graph.Entry V t f u := by
    have e (u) (l : Mem V u d) :=
      test_append H s.1 wc (s.1 _ dc _ pd) (s.1 _ ac _ m) (s.1 _ dc _ l)
    exact ⟨fun ⟨_,l,a,b⟩ => ⟨_,l,(e _ l).mp a,b⟩,fun ⟨_,l,a,b⟩ => ⟨_,l,(e _ l).mpr a,b⟩⟩
  constructor
  · intro e y
    constructor
    · intro m
      exact ⟨e.1 _ m,(q _ (e.1 _ m)).mp ((e.2 _ (e.1 _ m)).mp m)⟩
    rintro ⟨l,r⟩
    exact (e.2 _ l).mpr ((q _ l).mpr r)
  exact fun e => ⟨fun _ m => ((e _).mp m).1,fun _ l =>
    (e _).trans ((and_iff_right l).trans (q _ l).symm)⟩

theorem def_set [Nonempty U] (a d t : U) : ∃b, Levels.Def V (tests V) b a d t := by
  obtain ⟨c,s,w,ac,dc,_⟩ := H.ready a d t
  obtain ⟨q,h⟩ := H.kp.separate c (P:=fun z => Query V c a d z) (by unfold Query;kp_form)
  have test : Binary V (ValueAt V c a d t) := E1.bounded (by unfold ValueAt;kp_form)
  have total : TotalOn V q (ValueAt V c a d t) := by
    intro z m
    obtain ⟨_,f,k,p,l,j,_⟩ := (h z).mp m
    obtain ⟨x,r⟩ := H.kp.answer c a d t f p
    exact ⟨x,f,k,p,l,j,r⟩
  have single : SingleOn V q (ValueAt V c a d t) := by
    rintro z _ x y ⟨f,_,p,_,j,e⟩ ⟨f',_,p',_,j',r⟩
    obtain ⟨rfl,rfl⟩ := j.injective j'
    exact e.unique r H.kp
  obtain ⟨b,e⟩ := H.kp.image test total single
  refine ⟨b,?_,?_⟩
  · intro x m
    obtain ⟨z,l,f,k,p,n,j,r⟩ := (e x).mp m
    obtain ⟨_,_,_,_,_,u,v⟩ := (h z).mp l
    obtain ⟨rfl,rfl⟩ := j.injective u
    exact ⟨f,p,(H.can_use s w ac dc k (s.1 _ dc _ n)).mp v,(H.answer_iff s w ac dc n).mp r⟩
  intro f p r
  obtain ⟨F,P,e0,_,_⟩ := (H.asWindow s w).legal_preimage (b:=⟨a,ac⟩) (d:=⟨d,dc⟩) r
  have fc : Mem V f c := e0 ▸ F.property
  have pc := s.1 _ dc _ r.1
  obtain ⟨z,k,u⟩ := s.closed.pair _ _ fc pc
  obtain ⟨x,y⟩ := H.kp.answer c a d t f p
  have p0 := (h _).mpr ⟨k,f,fc,p,r.1,u,(H.can_use s w ac dc fc pc).mpr r⟩
  exact ⟨x,(e _).mpr ⟨z,p0,f,fc,p,r.1,u,y⟩,(H.answer_iff s w ac dc r.1).mp y⟩

#print axioms def_set
end Core
end
end GapStudy.Separation
