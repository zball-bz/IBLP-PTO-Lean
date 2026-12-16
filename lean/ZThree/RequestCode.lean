import ZThree.FiniteKeys

/-! The request code asks for the exact preimage of every
position, link, and ray map which happens to be in the image
of the guide. Endpoint flags have separate keys to preserve
the distinction between the external endpoint and lower points.
-/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

open Terms
open scoped Classical

noncomputable def parameter (d k : Obj D) :=
  if k=top D then natObj D (sheet d)
  else if fstOf k=tag D 0 then tag D 1
  else if fstOf k=tag D 1 then pos d (digit (sndOf k))
  else if fstOf k=tag D 2 then J d (digit (sndOf k))
  else rayAt d (digit (fstOf (sndOf k))) (digit (sndOf (sndOf k)))

theorem key_ne (x y : Obj D) : pair x y ≠ top D := by
  intro h
  have p := (mem_dbl (dbl x x) (dbl x x) (dbl x y)).mpr (.inl rfl)
  exact nat_zero _ (h ▸ (show mem _ (pair x y) from p))

@[simp] theorem parameter_zero : parameter d (top D)=natObj D (sheet d) := by
  rw [parameter,if_pos rfl]

@[simp] theorem parameter_flag (n : M.N) : parameter d (address D 0 n)=tag D 1 := by
  simp only [parameter,address,key_ne,fst_pair,if_false,if_true]

@[simp] theorem parameter_pos (n : M.N) : parameter d (address D 1 n)=pos d n := by
  simp [parameter,address,key_ne,(tag_injective D).eq_iff]

@[simp] theorem parameter_relay (n : M.N) : parameter d (address D 2 n)=J d n := by
  simp [parameter,address,key_ne,(tag_injective D).eq_iff]

@[simp] theorem parameter_ray (n m : M.N) : parameter d (rayKey D n m)=rayAt d n m := by
  simp [parameter,rayKey,addr,key_ne,(tag_injective D).eq_iff]

def UsedKey (d k : Obj D) :=
  IsKey t (tip A (sheet d)) k ∧
   (k=top D ∨ fstOf k≠tag D 0 ∨ pos d (digit (sndOf k))=top D)

def Asking (d g k x : Obj D) := UsedKey t d k ∧ At g x (parameter d k)

theorem cert_parameter (p : Datum H τ x) (q : Datum H τ y) :
    Datum H τ (fun z => parameter (x z) (y z)) := by
  unfold parameter
  refine choose_data (Rigid.eq q Datum.top) (cert_sheet p) ?_
  refine choose_data (Rigid.eq q.first (Datum.tag 0)) (Datum.tag 1) ?_
  refine choose_data (Rigid.eq q.first (Datum.tag 1)) (cert_pos p q.second.digit) ?_
  exact choose_data (Rigid.eq q.first (Datum.tag 2)) (cert_J p q.second.digit)
    (cert_rayAt p q.second.first.digit q.second.second.digit)

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem cert_UsedKey (p : Datum H τ x) (q : Datum H τ y) :
    Ground H τ (fun z => UsedKey t (x z) (y z)) := by
  unfold UsedKey IsKey
  lab_form

theorem cert_Asking (p : Datum H τ x) (q : Datum H τ y) (k : Datum H τ z)
    {w : X → Obj D} (r : Datum H τ w) :
    Ground H τ (fun u => Asking t (x u) (y u) (z u) (w u)) :=
  (cert_UsedKey t p k).and (q.entry r (cert_parameter p k))

#print axioms cert_Asking
end GapStudy.ThreeSort.Local.Obj.Lab
