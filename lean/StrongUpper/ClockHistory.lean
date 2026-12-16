/- Adapted from the shared YNext/ClockHistory.lean. This version takes a
common bare head with all positive cuts, without arithmetic truth. -/
import StrongUpper.ClockGate

/-! The raw clock locations and the two successor levels follow
OneYTruth/BareGap/{Done,Supply}.lean, Phyrion1343/WO-PTO-Lean
b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0.
Here each cell carries an entire predicate on the old universe.
The phase index is independent of a payment or a copying rule. -/
namespace GapStudy.GapNext.StrongUpper.Clock
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical (Axis)
open scoped Classical
noncomputable section
variable {m : ℕ} {B : Scene}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}

namespace Program
variable (F : Program B m) {g h c z u i : B.U} {L : B.U→B.U}
variable {j k : Fin m} {q x y : Stage B}


theorem bounded_has {u : Y→B.U} {o : Y→Stage B}
    (e : BoundedDef.Term Γ u) (t : BoundedDef.Term Γ (mark B ∘ o)) (j : Fin m) :
    BoundedDef.Def B.V Γ (fun y => F.Has (u y) (j,o y)) := by
  let Δ := {x : Y→B.U | BoundedDef.Term Γ x}
  have h := F.has_def (Γ:=Δ) (u:=u) (.inl e) j (o:=o) (.inl t)
  exact h.forget.comp id (fun _ m => m)

def Done (j : Fin m) (q : Stage B) (S : Plan B.H j.val (mark B q) c) (L : B.U→B.U)
    (x : Stage B) :=
  ∃ i, Mem B.V i c ∧ S.Tick (mark B x) i ∧
    ∃ a, Mem B.V a c ∧ Levels.Before B.V i a ∧
    ∃ b, Mem B.V b c ∧ Levels.Before B.V a b ∧ F.Has (L b) (j,x)

theorem done_def (S : Plan B.H j.val (mark B q) c) (H : PacketTower.Family B.V c g z L) :
    BoundedDef.Def B.V {mark B} (F.Done j q S L) := by
  let Γ : Set (Stage B→B.U) := {mark B}
  have a : BoundedDef.Term Γ (mark B) := .inl rfl
  let m := BoundedDef.Map.fst Γ (id : B.U→B.U)
  let n := BoundedDef.Map.fst (up Γ (id : B.U→B.U)) (id : B.U→B.U)
  let r := BoundedDef.Map.fst (up (up Γ id) id) (id : B.U→B.U)
  let o := BoundedDef.Map.fst (up (up (up Γ id) id) id) (id : B.U→B.U)
  let α := BoundedDef.Term.snd Γ (id : B.U→B.U)
  let β := BoundedDef.Term.snd (up Γ (id : B.U→B.U)) (id : B.U→B.U)
  let γ := BoundedDef.Term.snd (up (up Γ id) id) (id : B.U→B.U)
  let δ := BoundedDef.Term.snd (up (up (up Γ id) id) id) (id : B.U→B.U)
  let p := (m.trans n).trans (r.trans o)
  have w := PacketTower.exists_mem (BoundedDef.Term.const c) ((S.small (m.term a) α).and
    (PacketTower.exists_mem (BoundedDef.Term.const c) ((RowRec.before_small (n.term α) β).and
    (PacketTower.exists_mem (BoundedDef.Term.const c) ((RowRec.before_small (r.term β) γ).and
    (PacketTower.atLevel B.H g γ (F.bounded_has (o:=fun x => x.1.1.1.1) δ (p.term a) j)))))))
  apply w.congr
  intro x
  constructor
  · rintro ⟨i,mi,l,j,mj,p,k,mk,v,a,h,y⟩
    exact ⟨i,mi,l,j,mj,p,k,mk,v,(H.iff (.inl mk)).mp h ▸ y⟩
  rintro ⟨i,mi,l,j,mj,p,k,mk,v,y⟩
  exact ⟨i,mi,l,j,mj,p,k,mk,v,_,(H.iff (.inl mk)).mpr rfl,y⟩

theorem earlier (S : Plan B.H j.val (mark B q) c) (H : PacketTower.Family B.V c g z L)
    (e : S.Tick (mark B x) i) (l : y<x) (p : F.Done j q S L y) :
    F.Has (L i) (j,y) := by
  obtain ⟨u,_,h,a,ma,b,t,mt,d,w⟩ := p
  obtain ⟨lim,_,v⟩ := S.lim e
  have r := lim.up B.H H.run.1 v (S.inc h e l) ma b
  exact F.transfer w (H.nested B.H _ _ (lim.up B.H H.run.1 v r mt d) (.inl v))

def Witness (j : Fin m) (q : Stage B) :=
  ∃ c g z, Bare.Clock B.V B.H.height B.H.omega (j.val+1) (mark B q) c ∧
    Levels.History.Runs B.V c g z ∧ F.Has z (j,q)

theorem other (S : Plan B.H j.val (mark B q) c) (H : PacketTower.Family B.V c g z L)
    (e : S.Tick (mark B x) i) (l : k<j) (p : F.Witness k y) : F.Has (L i) (k,y) := by
  obtain ⟨t,v,u,h,r,w⟩ := p
  have mi := (S.lim e).2.2
  have mt := S.prev e l h
  obtain ⟨_,_,rr⟩ := r.2.2.2.2
  have same := Levels.History.coherent B.H r H.run (.inr rfl) (.inl (H.run.1.1 _ mi _ mt))
  have k := H.unique ((same _ _ _).mp rr)
  rw [k] at w
  exact F.transfer w (H.nested B.H _ _ mt (.inl mi))

end Program
#print axioms Program.done_def
#print axioms Program.other
end
end GapStudy.GapNext.StrongUpper.Clock
