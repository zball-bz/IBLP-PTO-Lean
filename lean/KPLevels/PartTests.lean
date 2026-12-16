import KPLevels.Parts

/-! Partial-table and single-step certificates are checked over
a common transitive carrier. Enlarging the carrier keeps the
answers for every tuple of parameters already present. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse Truth

theorem frame_def (q : Formula) (u : Term Γ f0) {σ : ℕ → X → U}
    (v : ∀ i, Term Γ (σ i)) :
    Def V Γ (fun z => InFrame V (f0 z) q (fun i => σ i z)) := by
  refine ⟨_,HeadTest.small q,fun j z => frame (f0 z) (fun i => σ i z) j,?_,fun _ => Iff.rfl⟩
  intro j
  by_cases e : j=13
  · subst j;exact u
  by_cases f : j=8
  · subst j;exact v 1
  by_cases g : j=0
  · subst j;exact v 0
  simp only [frame,e,f,g,if_false]
  exact v _

def partEnv (a d b t : U) (i : ℕ) :=
  if i=4 then a else if i=5 then d else if i=20 then b else t

def growEnv (a d t f z : U) (i : ℕ) :=
  if i=4 then a else if i=5 then d else if i=6 then t else if i=7 then f else z

def PartHere (V : Relation U) (c a d b t : U) :=
  InFrame V c Truth.Partial.check (partEnv a d b t)

def GrowHere (V : Relation U) (c a d t f z : U) :=
  InFrame V c Truth.Partial.growth (growEnv a d t f z)

theorem check_PartHere (u : Term Γ f0) (v : Term Γ f1)
    (w : Term Γ f2) (t : Term Γ f3) (s : Term Γ f4) :
    Def V Γ (fun z => PartHere V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z)) := by
  apply frame_def _ u (σ:=fun j x => partEnv (f1 x) (f2 x) (f3 x) (f4 x) j)
  intro j
  by_cases a : j=4
  · subst j;exact v
  by_cases b : j=5
  · subst j;exact w
  by_cases c : j=20
  · subst j;exact t
  simp only [partEnv,a,b,c,if_false];exact s

theorem check_GrowHere (u : Term Γ f0) (v : Term Γ f1)
    (w : Term Γ f2) (t : Term Γ f3) (s : Term Γ f4) (r : Term Γ f5) :
    Def V Γ (fun z => GrowHere V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z)) := by
  apply frame_def _ u (σ:=fun j x => growEnv (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) j)
  intro j
  by_cases a : j=4
  · subst j;exact v
  by_cases b : j=5
  · subst j;exact w
  by_cases c : j=6
  · subst j;exact t
  by_cases d : j=7
  · subst j;exact s
  simp only [growEnv,a,b,c,d,if_false];exact r

namespace Core
variable (H : Core V)
include H

theorem part_here (tr : Head.Trans V c) (wc : Mem V H.omega c) (ac : Mem V a c)
    (dc : Mem V d c) (bc : Mem V b c) (tc : Mem V t c) :
    PartHere V c a d b t ↔ Truth.Part V a d b t := by
  let A : Inside V c := ⟨a,ac⟩
  let D : Inside V c := ⟨d,dc⟩
  let B : Inside V c := ⟨b,bc⟩
  let T : Inside V c := ⟨t,tc⟩
  let σ := partEnv A D B T
  have e : (fun i => (σ i).val) = partEnv a d b t := by
    funext i;unfold σ partEnv;split_ifs <;> rfl
  unfold PartHere;rw [←e]
  exact (in_frame _ Truth.Partial.check_matrix σ).trans
    ((Truth.Partial.check_real (σ:=σ)).trans ((H.passage tr wc).kp_part H A D B T))

theorem grow_here (tr : Head.Trans V c) (wc : Mem V H.omega c) (ac : Mem V a c)
    (dc : Mem V d c) (tc : Mem V t c) (fc : Mem V f c) (zc : Mem V z c) :
    GrowHere V c a d t f z ↔ Truth.Partial.Next V a d t f z := by
  let A : Inside V c := ⟨a,ac⟩
  let D : Inside V c := ⟨d,dc⟩
  let T : Inside V c := ⟨t,tc⟩
  let F : Inside V c := ⟨f,fc⟩
  let Z : Inside V c := ⟨z,zc⟩
  let σ := growEnv A D T F Z
  have e : (fun i => (σ i).val) = growEnv a d t f z := by
    funext i;unfold σ growEnv;split_ifs <;> rfl
  unfold GrowHere;rw [←e]
  exact (in_frame _ Truth.Partial.growth_matrix σ).trans
    ((Truth.Partial.growth_real (σ:=σ)).trans ((H.passage tr wc).kp_growth H A D F T Z))

theorem growth [Nonempty U] (a d f t : U) : ∃s, Grow V a d f t s := by
  obtain ⟨c,v,w,h,k,l,m⟩ := H.room4 a d t f
  obtain ⟨s,q⟩ := H.kp.separate c (P:=GrowHere V c a d t f) (by
    exact check_GrowHere (.const _) (.const _) (.const _) (.const _) (.const _) ident)
  have inside {z} (p : Truth.Partial.Next V a d t f z) : Mem V z c := by
    rcases p with i|⟨x,_,p,r,_⟩
    · exact v.1 _ l _ i
    obtain ⟨y,b,u⟩ := v.closed.pair _ _ m (v.1 _ k _ r.1)
    exact H.same_pair u p ▸ b
  refine ⟨s,fun z => (q z).trans ?_⟩
  exact ⟨fun ⟨e,p⟩ => (H.grow_here v.1 w h k l m e).mp p,
    fun y => ⟨inside y,(H.grow_here v.1 w h k l m (inside y)).mpr y⟩⟩

#print axioms growth
end Core
end
end GapStudy.Separation
