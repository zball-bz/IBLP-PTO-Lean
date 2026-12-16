/-
Some proof steps adapted from BareGap/Shell and Gap/BoundedSep in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import OneYTruth.BareGap.Shell
import OneYTruth.BareGap.Spectrum
import OneYTruth.Gap.BoundedSep

/-! One block. Both graphs are already bounded by the old head.
This proof works in the given outer structure. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r t u v w x y z : U}

theorem collect (H : HeadData V) {P : Old V → Prop}
    (d : Def V {fun a : Old V => a.val} P) :
    ∃ g, Collect V P g := by
  obtain ⟨g,h,m⟩ := d.separate H H.carrier (fun a => (H.old _).mp a.property)
  refine ⟨g, fun x => ⟨fun hx => ?_,?_⟩⟩
  · let y : Old V := ⟨x,(H.old _).mpr (h _ hx)⟩
    exact ⟨y,rfl,(m y).mp hx⟩
  · rintro ⟨y,rfl,hy⟩
    exact (m y).mpr hy

theorem first (M : Ground V) : Global M.toHeadData 1 := by
  let H := M.toHeadData
  apply one_of_collect M
  · apply collect H
    refine (Def.head (Γ:={fun a : Old V => a.val}) H Shell.log_matrix (fun _ a => a) (fun _ => .inl rfl)).congr ?_
    intro x
    simp (disch := decide) only [LogEntry,EdgeCode.Sat,Shell.logCode,Real,
      Levels.history_real (Truth.checked _),bel,Mem,update_self,update_of_ne]
  intro z
  apply collect H
  let e (i : ℕ) (x : Old V) := if i = 3 then z else x
  refine (Def.head (Γ:={fun a : Old V => a.val}) H Shell.graph_matrix e ?_).congr ?_
  · intro i
    by_cases m : i = 3
    · exact .inr ⟨z.val,fun x => by simp [e,m]⟩
    exact .inl (show (fun x => (e i x).val) = (fun x : Old V => x.val) by simp [e,m])
  intro x
  simp (disch := decide) only [IdentityEntry,EdgeCode.Sat,Shell.graphCode,Real,
    Index.ordinal_real,Index.triple_real,update_self,update_of_ne,e,if_true,if_neg]

#print axioms first
end OmegaY.PTO.Gap.Thin.Bare.Reglue
