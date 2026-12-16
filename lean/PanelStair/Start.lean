import PanelStair.Budget

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
variable {a o : A.N}

theorem scene_first (a : Live A s) (h : Scene A s x (m+1)) :
    Reach A (pile A s (laterRow A s x 0)) := by
  have d := chain_after a h (zero_bound _ _)
  rwa [chain_zero] at d

theorem scene_form (h : Stair A s a u m x) (w : Live A s) :
    Form A s (laterRow A s x 0) :=
  ⟨h.beginAt.literal,scene_first w h.scene,h.beginAt.large⟩

namespace Stair
variable (d : Stair A s a u m x) (w0 : Live A s)
include d w0

theorem work (zero : slot A s a=0) (one : slot A s u=1)
    (flag : start A s (tip A s) ↔ start A s a) (cold : ¬hot A s (tip A s))
    (bridge : ¬start A s a → shut A s a (tip A s)) (last : slot A s (tip A s)=0) :
    Work A s (laterRow A s x 0) := by
  have f := d.firstEdge
  have w := w0.1.stem
  have b := d.beginAt
  have no := fun h => (pos_one A).ne' (one.symm.trans (w.begins _ f.right h))
  refine ⟨scene_form d w0,?_,d.central _ (zero_bound _ _),d.parent w,by rw [b.left,zero],
    ?_,?_,?_,fun h => (cold h).elim,?_,?_⟩
  · intro i j z c
    obtain ⟨rfl,rfl,_⟩ := d.only w c
    exact f
  · rw [b.left,b.piv];exact shut.single w f no
  · rw [b.first];exact fun _ _ l h => (l.not_ge h).elim
  · rw [b.left,b.first];exact bridge
  · intro i j z c
    obtain ⟨rfl,rfl,rfl⟩ := d.only w c
    exact ⟨w.top,last.trans zero.symm,flag⟩
  intro i j z c h
  have q := (d.only w c).2.1
  exact ((pos_one A).ne' (one.symm.trans ((congrArg _ q.symm).trans h))).elim

theorem retarget (q : Prune A s t) (e : tip A t=tip A s) : Stair A t a u m x := by
  have u0 := q.common
  rw [e] at u0
  have eq : nxt A t=nxt A s := by rw [nxt,nxt,q.raw]
  have f (i : A.N) : laterRow A t x i=laterRow A s x i := by rw [laterRow,eq]
  refine ⟨by rw [q.raw];exact d.prefix0,d.length.trans (congrArg (·+m) eq.symm),d.real,
    u0.edges d.firstEdge (d.less w0.1.stem).le,?_,?_,?_,?_⟩
  · rw [f,Start_iff,e]
    exact Start_iff.mp d.beginAt
  · intro i l
    rw [f,f,eq];exact d.steps _ l
  · intro i l
    rw [f]
    have p := d.central i l
    exact u0.edges p (w0.1.stem.max _ p.right)
  rw [f,d.endAt,e]
end Stair

def promoted (A : World) (s o : A.N) := raise A s (tip A s) o
theorem promoted_def {Γ : Context} {s o : Value Γ} (h0 : Term Γ s) (h1 : Term Γ o) :
    Term Γ (fun A ctx => promoted A (s A ctx) (o A ctx)) := by
  unfold promoted
  route_form


theorem promoted_data (a : Stem A s) (o) :
    Edited A s (tip A s) 0 o 0 0 (promoted A s o) := trim_correct a a.top _ _ _ _

theorem promoted_prune (a : Stem A s) (b : slot A s (tip A s)≠0 ∨ o≠0) :
    Prune A s (promoted A s o) := raise_prune a a.top b

theorem promoted_shut (d : Stem A s) (b : slot A s (tip A s)≠0)
    (h : shut A s a (tip A s)) :
    shut A (promoted A s 0) a (tip A (promoted A s 0)) := by
  have e := promoted_data d 0
  have v := promoted_prune d (o:=0) (.inl b)
  rw [e.tip]
  intro i m l u
  rcases u.eq_or_lt with rfl|u
  · exact fun z => e.endAt.start.mp z rfl
  have t := (e.early _ u).symm
  exact mt (t.start m).mp (h _ (v.sub m) l u.le)

#print axioms Stair.work
#print axioms Stair.retarget

end
end GapStudy.ThreeSort.Local.Arith.Moves
