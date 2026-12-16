import YNext.MultiPool
import Tiers.Induction

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {u₀ z₀ : Y→B.U} {r₀ t₀ : Y→Index B m}
variable {a₀ b₀ : Moment B m} {s t p : Index B m} {R S : Table B m}
variable {A C : Y→Table B m}

namespace Script
variable (F : Script B m) {g h l u v : B.U}

open RowRec.Stacked (Schedule)
open Bare.Reglue (Book)
variable {c : B.U} {G : Book B.H c} (D : Schedule G (Dimension.extra B) m)


theorem build (a : Bare.Endpoint.Gate B.H u v)
    (past : ∀ b, RowRec.Stacked.Live b → b<t → F.Has u b) : F.Has v t := by
  obtain ⟨A,D,P,tr,m,row,step⟩ := a.next
  let Γ : Set (B.U × B.U → B.U) := {Prod.fst, Prod.snd}
  have w : Def B.H Γ (fun x => F.write t x.1 x.2) :=
    F.write_def _ (.inl (by simp [Γ])) (.inl (by simp [Γ]))
  have j : BoundedDef.Available B.V Γ u A := by
    rintro _ (rfl|h)
    · exact .inr ⟨u,m,fun _ => rfl⟩
    change _=_ at h
    rw [h];exact .inl fun _ => rfl
  obtain ⟨g,e,f⟩ := Local.placement w u A v D P tr
    (fun _ h => tr _ m _ (a.safe _ h)) j row step
  exact ⟨g,e,F.certify past (fun s => tr _ m _ (a.safe _ (.old s.property))) f⟩

def Done (s : Index B m) :=
  ∃ i j, D.StepAt s i j ∧ F.Has (G.L j) s

theorem done_small : RowRec.Small B.H (F.Done D) := by
  intro X Γ s t
  let a := BoundedDef.Map.fst Γ (id : B.U→B.U)
  let b := BoundedDef.Map.fst (up Γ (id : B.U→B.U)) (id : B.U→B.U)
  let d := BoundedDef.Map.fst (up (up Γ (id : B.U→B.U)) id) (id : B.U→B.U)
  let e := BoundedDef.Map.fst (up (up (up Γ (id : B.U→B.U)) id) id) (id : B.U→B.U)
  let α := BoundedDef.Term.snd Γ (id : B.U→B.U)
  let β := BoundedDef.Term.snd (up Γ (id : B.U→B.U)) (id : B.U→B.U)
  let γ := BoundedDef.Term.snd (up (up Γ (id : B.U→B.U)) id) (id : B.U→B.U)
  let δ := BoundedDef.Term.snd (up (up (up Γ (id : B.U→B.U)) id) id) (id : B.U→B.U)
  have q := PacketTower.exists_mem (BoundedDef.Term.const c) ((D.small (t.comp a) α).and
    (PacketTower.exists_mem (BoundedDef.Term.const c) ((RowRec.before_small (b.term α) β).and
    (PacketTower.exists_mem (BoundedDef.Term.const c) ((RowRec.before_small (d.term β) γ).and
    (PacketTower.atLevel B.H G.g γ (has_small F δ (t.comp ((a.trans b).trans (d.trans e))))))))))
  apply q.congr
  intro x
  constructor
  · rintro ⟨y,_,r,i,k,p,j,z,w,l,f,h⟩
    change D.tick (s x)=y at r;subst y
    exact ⟨i,j,⟨k,p,z,w⟩,(G.F.iff (.inl z)).mp f ▸ h⟩
  rintro ⟨i,j,⟨b,p,d,v⟩,h⟩
  exact ⟨_,D.below _,rfl,i,b,p,j,d,v,_,(G.F.iff (.inl d)).mpr rfl,h⟩
end Script
#print axioms Script.build
#print axioms Script.done_small
end
end YNext.Inside.Language.Multi
