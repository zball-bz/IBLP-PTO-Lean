import ZThree.LabelPatch

/-! Literal/actual conversion of all positions at once. Each
operation is readable in the bounded language for use in later
inductions with nonstandard numerical indices. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {S : Space D}

theorem check_patch (a b g h : Obj D) :
    patch a b g=h ↔ (∀ z, mem z h → z=pair (fstOf z) (sndOf z)) ∧
      (∀ i, before i h → ∀ j, before j h → At h i j →
        ∃ y, before y g ∧ At g i y ∧ replaceAt a b y=j) ∧
      ∀ i, before i g → ∀ j, before j (pair g b) →
        (∃ y, before y g ∧ At g i y ∧ replaceAt a b y=j) → At h i j := by
  refine test_graph (R:=fun i j => ∃ y, before y g ∧ At g i y ∧ replaceAt a b y=j) ?_
    (fun _ _ ⟨_,_,h,k⟩ => new_bound ⟨_,h,k⟩)
  exact ⟨(patch_eq _ _ _).1,fun _ _ => patch_at.trans (exists_congr fun _ =>
    (and_iff_right_of_imp fun w => w.1.bounds.2).symm)⟩

theorem cert_patch (p : Datum H τ x) (q : Datum H τ y) (r : Datum H τ z) :
    Datum H τ (fun w => patch (x w) (y w) (z w)) := by
  refine Datum.from_graph (fun _ m => patch_owned (p.owned _ m) (q.owned _ m) (r.owned _ m))
    (fun {S} l k _ m => patch_owned (W:=.atLimit S l)
      (p.bound l k _ m) (q.bound l k _ m) (r.bound l k _ m)) ?_
  simp only [check_patch]
  lab_form

noncomputable def rebase (a b d : Obj D) :=
  board D (sheet d) (patch a b (labels d)) (arrows d) (rays d)

noncomputable abbrev display (a d : Obj D) := rebase a (top D) d
noncomputable abbrev actualCode (a d : Obj D) := rebase (top D) a d

theorem cert_rebase (p : Datum H τ x) (q : Datum H τ y) (r : Datum H τ z) :
    Datum H τ (fun w => rebase (x w) (y w) (z w)) :=
  cert_board (cert_sheet r) (cert_patch p q (cert_labels r)) (cert_arrows r) (cert_rays r)

theorem cert_display (p : Datum H τ x) (q : Datum H τ y) :
    Datum H τ (fun w => display (x w) (y w)) := cert_rebase p Datum.top q

theorem cert_actualCode (p : Datum H τ x) (q : Datum H τ y) :
    Datum H τ (fun w => actualCode (x w) (y w)) := cert_rebase Datum.top p q

@[simp] theorem rebase_sheet : sheet (rebase s u d)=sheet d := sheet_board _
@[simp] theorem rebase_labels : labels (rebase s u d)=patch s u (labels d) := labels_board _
@[simp] theorem rebase_arrows : arrows (rebase s u d)=arrows d := arrows_board _
@[simp] theorem rebase_rays : rays (rebase s u d)=rays d := rays_board _
@[simp] theorem rebase_J (n : M.N) : J (rebase s u d) n=J d n := by rw [J,rebase_arrows];rfl
@[simp] theorem rebase_ray (n m : M.N) : rayAt (rebase s u d) n m=rayAt d n m := by
  rw [rayAt,rebase_rays];rfl

theorem rebase_owned (H : Gauge W K P G) (a : W.has s) (b : W.has u) (p : W.has d) :
    W.has (rebase s u d) :=
  (cert_rebase (Datum.var (H:=H) (τ:=OneArg D) (x:=id) rfl).fst.fst
    (Datum.snd _ _).fst (Datum.snd _ _)).owned ((s,u),d) (((Active.one a).extra b).extra p)

#print axioms cert_rebase
end GapStudy.ThreeSort.Local.Obj.Lab
