import RealGap.Witness
import OneYTruth.BareGap.Realization

/-! There are arbitrarily high old cuts closed under the actual budget map,
including its values at nonstandard positions. Use one bounded request in the old hull lemma. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}

open BoundedDef Bare GapStudy.RealGap
noncomputable section

def cost (H : HeadData V) (x : O H) := refineAt H (next H x) (zNum H) (zNum H)

abbrev Limit (H : HeadData V) :=
  {x : O H // zero H < x ∧ ∀ y, y < x → cost H y < x}

def request (H : HeadData V) (x y : U) :=
  ∃ j, x = digit H j ∧ y = digit H (cost H j)

theorem request_read (H : HeadData V) : Small₂ V (request H) := by
  intro X Γ f g u v
  have e := finish_last (H:=H) (x:=@Prod.snd X (O H)) (Term.snd Γ (digit H))
  exact ((Def.eq (u.fst _) (Term.snd _ _)).and
    (e.bind (digit_bound H) (S:=fun z => g z.1.1 = digit H z.2)
      (Def.eq ((v.fst _).fst _) (Term.snd _ _)))).ex (digit_bound H)

theorem head_trace (H : HeadData V) (a : Old V) (tr : Head.Trans V a.val) :
    ∃ b : O H, ∀ j, j < b ↔ Mem V (digit H j) a.val := by
  obtain ⟨b,m⟩ := H.model.separate _ (Thin.Index.Pure.ordinal_matrix 0)
    (fun e => (show (2:ℕ) ≠ 0 by decide) (TupleCode.ord_slots 0 2 e)) (fun _ => a)
    (fun _ _ => False)
  have t : Trace (part V) a b := by
    intro z
    simpa only [Thin.Index.ordinal_real,update_self] using m z
  have o := t.ord (show Head.Trans (part V) a from fun _ u _ v => tr _ u _ v)
  exact ⟨asOrd H b o,fun j => (t (obj H j)).trans (and_iff_left (ord H j))⟩

theorem cofinal (K : Ground V) (i : O K.toHeadData) :
    ∃ b : Limit K.toHeadData, i < b.val := by
  let H := K.toHeadData
  obtain ⟨_,a,_,_,_,_,m,p,tr,_,r⟩ :=
    Skolem.closure K (I:=Unit) (F:=fun _ => request H) (fun _ => request_read H)
      (t:=H.omega) (Canonical.omega_below H) ((H.old _).mp (obj H i).property)
  obtain ⟨b,k⟩ := head_trace H ⟨a,(H.old _).mpr m⟩ tr
  have l := (k i).mpr p
  refine ⟨⟨b,(zero_le H i).trans_lt l,?_⟩,l⟩
  intro y v
  obtain ⟨z,n,j,e,rfl⟩ := r () _ ((k _).mp v)
    ⟨_,(H.old _).mp (obj H (cost H y)).property,y,rfl,rfl⟩
  obtain rfl := obj_inj H (show obj H y = obj H j from Subtype.ext e)
  exact (k _).mpr n

#print axioms cofinal
end
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

