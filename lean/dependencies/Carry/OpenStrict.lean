/-
Proofs adapted from BareGap/Lower in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
The full free-table order is proved at the ω packet. No common set for the final block is assumed.
-/
import Carry.OpenGuard
import Carry.IntegerPoints

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Endpoint BoundedDef _root_.OmegaY.PTO.Gap.Thin.Canonical
open OneY.PairPTO.Window.Relax Ordinal
variable {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {P : N → Prop}

open Transfer Fml in
theorem linearSubset {i : ℕ} (h : Transfer standard W P)
    (a : IsStrictTotalOrder ℕ (standard i)) (D : N → Prop) :
    IsStrictTotalOrder {x // D x} (fun x y => W i x.val y.val) := by
    have t := h.truth (all' 0 (all' 1 (arr (rel i 0 1).neg
      (arr (rel i 1 0).neg (.eq 0 1))))) (by simp [arr,all',Fml.Pure])
      (by simp [real_all,real_arr,Real]; exact a.trichotomous)
      (fun _ => Classical.arbitrary N)
    have v := h.truth (all' 0 (rel i 0 0).neg)
      (by simp [all',Fml.Pure]) (by simp [real_all,Real,a.irrefl]) (fun _ => Classical.arbitrary N)
    have s := h.truth (all' 0 (all' 1 (all' 2 (arr ((rel i 0 1).and (rel i 1 2)) (rel i 0 2)))))
      (by simp [all',arr,Fml.Pure]) (by simp [real_all,real_arr,Real]; exact a.trans)
      (fun _ => Classical.arbitrary N)
    simp [real_all,real_arr,Real] at t v s
    exact { irrefl := fun x => v x.val
            trans := fun x y z => s x.val y.val z.val
            trichotomous := fun x y b c => Subtype.ext (t _ _ b c) }



noncomputable def large (d : ℕ) : Presentation :=
  ⟨Free.compareCode (d+1), Serial.Sort.compOrder (d+1),
    (Presentation.family_exists Serial.Sort.compOrder Free.uniform_cmp).choose_spec.2 (d+1),
    Serial.Sort.ordered (Nat.succ_pos d)⟩

theorem large_bound (d : ℕ) : seedRank (d+2) ≤ (large d).otp := by
  rw [←free_exact]
  apply ciSup_le
  intro m
  refine (Free.strict d m).le.trans ?_
  letI := (large d).wo
  letI := (Free.tree (Nat.succ_pos d) m).wo
  apply type_le_iff'.mpr
  refine ⟨⟨⟨Subtype.val,Subtype.val_injective⟩,fun {x y} => ?_⟩⟩
  change Serial.Sort.compOrder (d+1) x.val y.val ↔
    standard (Free.orderCode (d+1)) x.val y.val
  rw [Free.order_eq (Nat.succ_pos d)]

theorem whole_tree (d : ℕ) : proves (trueOnce d) (Declared.ofFull (large d)) := by
  apply pack_truth
  intro U V M supply g model
  let H := M.toHeadData
  obtain ⟨A,h,law,mix,_⟩ := g.arithmetic
  letI := numOrder H
  letI : Zero (Num V) := ⟨A.zero⟩
  let C := Endpoint.arithmetic g h law mix
  obtain ⟨w⟩ := OpenBand.initial_rows M supply g.frame h law mix
  obtain ⟨u,e,f⟩ := Enumeration.head_bijection H M.hc (w.lo.trans w.mid) w.hi
  obtain ⟨s⟩ := w.portfolio C e f
  have tr := model.transfer (fun _ => False)
  have lin : IsStrictTotalOrder ℕ (standard (Free.orderCode (d+1))) := by
    rw [Free.order_eq (Nat.succ_pos d)]
    letI := Serial.Sort.ordered (Nat.succ_pos d)
    infer_instance
  refine ⟨linearSubset tr lin (Descent.inside (Tests V) none),?_⟩
  intro Y hy prog x _
  have adm : Geo.Ad C.raw.M Y :=
    real_calc (f := id) (Eval.number H (.inl rfl)) hy
  exact Serial.Wide.all (d:=d) tr C.raw s Y adm
    (fun i prev => prog i trivial fun j _ l => prev j l) x

theorem above_seed (d : ℕ) : seedRank (d+2) < pto (once d) :=
  (large_bound d).trans_lt (above (Free.programs (d+1) 0).2 (whole_tree d))

theorem strict_open (d : ℕ) :
    seedRank (d+2) < pto (loose d) ∧ pto (loose d) ≤ seedRank (d+3) :=
  ⟨(above_seed d).trans_le (once_le d),(open_bounds d).2⟩

theorem strict_previous (d : ℕ) :
    pto (plus (d+1)) < pto (once d) ∧ pto (once d) ≤ pto (loose d) ∧
      pto (loose d) ≤ pto (minus (d+2)) := by
  rw [(integer_points (by omega : 0<d+1)).2,(integer_points (by omega : 0<d+2)).1]
  exact ⟨above_seed d,once_le d,(strict_open d).2⟩

theorem grows : StrictMono (fun d => pto (loose d)) :=
  strictMono_nat_of_lt_succ fun d => (strict_open d).2.trans_lt (strict_open (d+1)).1

theorem short_grows : StrictMono (fun d => pto (once d)) :=
  strictMono_nat_of_lt_succ fun d => ((once_le d).trans (strict_open d).2).trans_lt
    (above_seed (d+1))

#print axioms large_bound
#print axioms whole_tree
#print axioms strict_open
#print axioms strict_previous
#print axioms grows
#print axioms short_grows
end OmegaY.PTO.Gap.Thin.Bare.Reglue
