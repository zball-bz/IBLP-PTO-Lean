import GapNext.DynamicInterior

/-! A strictly earlier root supplies the whole transfinite static hierarchy in
a bounded interval. This realizes the ordinary TBMS closure criterion locally.
The freezing argument uses TBMS/PTO/Ceiling from WO-PTO-Lean b4dc246,
Apache-2.0. -/
namespace GapStudy.GapNext.Dynamic
open OneY.PairPTO OneY.PairPTO.Window.Relax
open OneY.PairPTO.Source (Request schedule fair Stage)
open Ordinal
variable {r m n i j k c u p q a t l : ℕ}


open scoped Ordinal
open TBMS.PTO OmegaY.PTO.Gap
variable {p x y z w : Point (r+1)}

noncomputable def depth (x : Point (r+1)) := typein (α:=Point (r+1)) (· < ·) x

theorem closure (u : p < x) (o : x < y) (b : y < z) (l : z < w)
    (h : Edge x y z) (v : Edge p x w) : ClosedAboveOmega (depth x) := by
  let R : Point (r+1) → Point (r+1) → Prop := (· < ·)
  constructor
  · obtain ⟨i,j,k,_,ij,jk,kx,e⟩ := reflect o b l h v u
    exact (omega_lower e ij).trans_lt ((typein_lt_typein R).mpr (jk.trans kx))
  intro L wo t
  obtain ⟨t₀,ht⟩ := typein_surj R (t.trans (typein_lt_type R x))
  have tx : t₀ < x := (typein_lt_typein R).mp (ht.trans_lt t)
  obtain ⟨i,j,k,ti,ij,jk,kx,e⟩ := reflect o b l h v tx
  obtain ⟨a,ka,ax⟩ := limit_left v kx
  have names (i : Nat) := typein_surj R ((typein_lt_type L i).trans
    (t.trans (typein_lt_type R x)))
  choose g hg using names
  have inc : ∀ ⦃i j⦄, L i j → g i < g j := by
    intro i j e
    apply (typein_lt_typein R).mp
    rw [hg,hg]
    exact (typein_lt_typein L).mpr e
  have gap (n : Nat) : g n < i := by
    refine (_root_.lt_trans ?_ ti)
    exact (typein_lt_typein R).mp (by rw [hg,ht];exact typein_lt_type _ _)
  let W := freeze g inc gap ij jk e
  letI q := TBMS.PTO.Fair.ordered W
  obtain ⟨d⟩ := TBMS.PTO.Fair.embed W
  let emb : TBMS.PTO.Fair.Lt L ↪r Subrel R (fun i => R i a) :=
    ⟨⟨fun j => ⟨(d j).val,(d j).property.2.trans_lt ka⟩,
      fun _ _ e => d.injective (Subtype.ext (congrArg (fun u : {v : Point (r+1) // R v a} => u.val) e))⟩,d.map_rel_iff⟩
  refine ⟨q,emb.ordinal_type_le.trans_lt ?_⟩
  rw [type_subrel]
  exact (typein_lt_typein R).mpr ax

theorem first_cap : TBMS.PTO.tbmsType < SpineOrder.rank 7 := by
  have h : ClosedAboveOmega (depth (r:=4) (original 1 (by decide))) :=
    closure (p:=original 0 (by decide)) (y:=original 2 (by decide))
      (z:=original 3 (by decide)) (w:=original 4 (by decide))
      (initial_lt _ _ (by decide) _) (initial_lt _ _ (by decide) _)
      (initial_lt _ _ (by decide) _) (initial_lt _ _ (by decide) _)
      (initial_edge _ _ _ (by decide) (by decide) _)
      (initial_edge _ _ _ (by decide) (by decide) _)
  have f := TBMS.PTO.least_closed.2 h
  letI := order (r:=5) (by decide)
  exact f.trans_lt (((typein_lt_typein (@lt 5)).mpr (initial_lt 1 2 (by decide) (by decide))).trans_le
    (original_bound (by decide : 0<5) 2 (by decide)))

theorem tbms_weak : type TBMS.PTO.Before <
    Fragments.size ThreeSort.Arithmetic.convention Weak.W :=
  first_cap.trans (Spines.strict 7)

theorem tbms_open : type TBMS.PTO.Before < Thin.Bare.pto (Thin.Bare.Reglue.loose 0) :=
  tbms_weak.trans_eq Weak.exact_pto

#print axioms closure
#print axioms first_cap
#print axioms tbms_weak
#print axioms tbms_open
end GapStudy.GapNext.Dynamic

