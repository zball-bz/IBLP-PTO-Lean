import GapNext.PhaseAgreement
import GapNext.WAdd

/-! From a readable clipped schedule to a transitive-level presentation,
including the actual addition charts and the old height's non-enumerability. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
open NameEval NameEval.Schedule NameEval.Schedule.Clips
open Bare Bare.Reglue
variable {K : Ground V} {b c d : Limit K.toHeadData} {s t : Symbol K.toHeadData 0}

abbrev source (K : Ground V) : OldDef.Base := ⟨_,_,K.toHeadData⟩

structure Patch (K : Ground V) (b : Limit K.toHeadData) where
  R : Schedule.History 0 (source K)
  active : Clips.Solution b R
  S : Names.System (Index K.toHeadData 0) (Symbol K.toHeadData 0)
  tab : S.toTable = active.table K.vl
  P : ℕ → S.Obj → S.Obj → Prop
  C : Coding K.toHeadData P
  M : Windowed.Model K.toHeadData b S P
  copy : Copy C M.head
  early : EarlyTable K.toHeadData 0 S
  old : ∀ x, (copy.e x).val = EarlyTable.view K.vl S x
  names : NameRead S C
  rows : Assembly.Rows (B:=source K) S b

theorem patch {R : Schedule.History 0 (source K)} (s : Clips.Solution b R) :
    Nonempty (Patch K b) := by
  obtain ⟨S,P,C,m,d,T,r,u,a⟩ := s.names K.vl
  have y := Assembly.local_rows (B:=source K) (n:=b) K.vl m d T r u
  obtain ⟨Q,e,M,F,t⟩ := Interior.new_model T K.vl (Assembly.interior (source K) b) d.early y
  exact ⟨R,s,S,a,Q,C.retag e,M,F,T,t,d,r⟩

namespace Patch
variable (A : Patch K b)

theorem boundary : A.M.level ⟨_,Assembly.interior (source K) b⟩ = A.M.head.carrier := by
  apply Canonical.ext A.M.head
  intro x
  rw [A.M.level_show,show (⟨_,Assembly.interior (source K) b⟩ : Slot K.toHeadData 0 b).val =
    blockEnd K.toHeadData 0 from rfl,A.early.cut_level K.vl,← A.M.head.old]
  constructor
  · rintro ⟨z,rfl⟩
    rw [← A.old]
    exact (A.copy.e z).property
  intro u
  obtain ⟨z,t⟩ := A.copy.e.surjective ⟨x,u⟩
  exact ⟨z,(A.old z).symm.trans (congrArg Subtype.val t)⟩

theorem query : HeadClock.Model.Query A.S A.C := NameRead.query A.names A.early.stage

theorem holds (i : Slot K.toHeadData 0 b) : A.M.Has i :=
  Assembly.histories (B:=source K) K.vl A.early A.M A.copy A.old A.names A.rows i

theorem no : ¬ ∃ f, Graph.Surj A.P f A.M.head.omega A.M.head.height := by
  let D : Digits A.C A.M.head.height := {
    val := fun j => A.M.idx (A.M.base j)
    inside := fun j => (A.M.heights_iff A.query A.copy _).mpr ⟨_,rfl⟩
    lt := fun l => A.M.idx_mem.mpr (base_lt K.toHeadData 0 l)
    query := fun i t => A.M.base_read (i:=i) A.query t }
  rintro ⟨f,r⟩
  exact K.no (D.pull A.M.head A.copy.num A.copy.num.surjective
    (fun i p => A.copy.num_read (i:=i) p) r)

noncomputable def ground : Ground A.P := ⟨A.M.head,A.copy.ac K.ac,A.copy.hc K.hc
  (congrArg (fun x : Old A.P => x.val) A.copy.omega),A.copy.vl K.vl,A.no⟩

theorem localHist : LocalHist A.P := by
  intro x o
  obtain ⟨i,rfl⟩ := (A.M.ordinal_iff _).mp o
  obtain ⟨g,_,t⟩ := A.holds i
  exact ⟨_,_,t⟩

theorem cover (x : A.S.Obj) : ∃ i g y, Runs A.P i g y ∧ Mem A.P x y := by
  obtain ⟨j,t,m⟩ := A.M.rows.cover x
  let i : Slot K.toHeadData 0 b := ⟨j,t⟩
  obtain ⟨g,_,r⟩ := A.holds i
  exact ⟨_,_,_,r,(A.M.level_show i _).mpr m⟩

theorem sum (j : O K.toHeadData) (h : j < b.val) :
    ∃ y, Thin.Index.Plus A.P A.M.head.height (A.copy.e (obj K.toHeadData j)).val y :=
  ⟨_,A.M.sum_at A.query A.copy A.boundary j h⟩

theorem classify {x : A.S.Obj} (o : Head.Ord A.P x) : Mem A.P x A.M.head.height ∨
    ∃ j : O K.toHeadData, j < b.val ∧
      Thin.Index.Plus A.P A.M.head.height (A.copy.e (obj K.toHeadData j)).val x :=
  A.M.classify A.query A.copy A.boundary o

#print axioms ground
#print axioms sum
#print axioms classify
end Patch
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

