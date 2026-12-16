/-
Adapted from BareGap/Lower.lean in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Apply the mixed endpoint ledger to histories with all prices. Remove true arithmetic before comparing the ordinals.
-/
import Carry.TransportFree
import Carry.PadFree
import OneYTruth.BareGap.Lower

namespace OmegaY.PTO.Gap.Thin.Bare.Free
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OneY.PairPTO.Calibration
open Reduct Endpoint BoundedDef _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {P : N → Prop}

open Transfer Fml in
private theorem linear {i : ℕ} (h : Transfer standard W P)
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

theorem local_tree (d m : ℕ) : proves (trueLocal (d+1)) (tree (Nat.succ_pos d) m) := by
  apply local_truth
  intro U V M supply g model
  let H := M.toHeadData
  obtain ⟨A,h,law,mix,_⟩ := g.arithmetic
  letI := numOrder H
  letI : Zero (Num V) := ⟨A.zero⟩
  let C := arithmetic g h law mix
  obtain ⟨w⟩ := ready M supply g.frame h law mix (d+m+1)
  obtain ⟨u,e,f⟩ := Enumeration.head_bijection H M.hc (w.lo.trans w.mid) w.hi
  obtain ⟨s⟩ := w.start C e f (Nat.le_add_right d m)
  have tr := model.transfer (fun _ => False)
  have lin : IsStrictTotalOrder ℕ (standard (orderCode (d+1))) := by
    rw [order_eq (Nat.succ_pos d)]
    letI := OneY.PairPTO.Window.Relax.Serial.Sort.ordered (Nat.succ_pos d)
    infer_instance
  refine ⟨linear tr lin (Descent.inside (Tests V) (domainCode (d+1) m)),?_⟩
  intro Y hy
  have adm : Geo.Ad C.raw.M Y :=
    real_calc (f := id) (Eval.number H (.inl rfl)) hy
  exact OneY.PairPTO.Window.Relax.Serial.fixed (d := d) (m := m) tr C.raw s Y adm


open OneY.PairPTO.Window.Relax
theorem width_bound (r m : ℕ) :
    cost r m < pto (minus (r+1)) :=
  (strict r m).trans_le (fixed_lower (Nat.succ_pos r) m (local_tree r m))

#print axioms local_tree
#print axioms width_bound
end OmegaY.PTO.Gap.Thin.Bare.Free
