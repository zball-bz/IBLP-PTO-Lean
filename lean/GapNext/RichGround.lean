import GapNext.RichNoEnum
import GapNext.OpenGlue

/-! The full Henkin class extension has a common old head and a placement.
Numerical agreement is read using the plain auxiliary copy, whereas bounded classes
of objects can use free family parameters. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
    {A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)} {P Q : X → Prop}

open Reduct Thin SetTree.Build.Relative
variable (G : Local.Ground B)
noncomputable section

def oldClass (G : Local.Ground B) : Tower.HeadClass B G.ar where
  M := HC
  formula := fun t => Simple.of_old (hc_property t)
  trans _ u _ t := u.down t
  omega := omega_hc G.ar
  model := head G.ar

abbrev V := (oldClass G).rel
abbrev H := (oldClass G).head G.low
abbrev frame (B : ThreeSort.Model) := Weak.Finite.frame (M:=B) (n:=0) Fin.elim0

def copy : Aux.Copy (H G) (frame B) G.ar := by
  letI := B.num
  letI := B.real
  let h := Weak.Finite.plain (M:=B) (n:=0) Fin.elim0 G
  let L := Bare.Shell.classHead h G.ar
  let f := (L.copy (L.height h)).symm.trans ((oldClass G).copy (oldClass G).height)
  refine (L.inside h).move (G:=H G) f ?_ ?_
  · intro x y
    have l := L.faithful (L.height h) ((L.copy _).symm x) ((L.copy _).symm y)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at l
    exact l.symm
  let w : Subtype L.M := ⟨_,L.omega⟩
  change (oldClass G).copy _ ((L.copy _).symm (NatPlus.wObj (L.head h))) = _
  rw [show (L.copy (L.height h)).symm (NatPlus.wObj (L.head h))=w from
    (L.copy _).symm_apply_eq.mpr rfl]
  rfl

theorem copy_proj (y : Old (V G)) :
    (copy G).j y = (((oldClass G).copy (oldClass G).height).symm y).val := by
  letI := B.num
  letI := B.real
  let h := Weak.Finite.plain (M:=B) (n:=0) Fin.elim0 G
  let L := Bare.Shell.classHead h G.ar
  exact congrArg (fun v : Subtype L.M => v.val) ((L.copy (L.height h)).symm_apply_apply
    (((oldClass G).copy (oldClass G).height).symm y))

theorem covers (x : SetTree.Obj G.ar) :
    SetTree.Build.Relative.HC x ↔ ∃ y, (copy G).j y=x := by
  constructor
  · intro u
    exact ⟨(oldClass G).copy _ ⟨x,u⟩,by
      rw [copy_proj,Equiv.symm_apply_apply]⟩
  rintro ⟨y,rfl⟩
  rw [copy_proj]
  exact (((oldClass G).copy _).symm y).property

def ground (a : Tall G.ar) : Bare.Ground (V G) :=
  let L := oldClass G
  let e := L.copy L.height
  let m := L.faithful L.height
  let w : Subtype L.M := ⟨_,L.omega⟩
  ⟨H G,HeadClock.iso_ac e m w (head_choice G.ar),HeadClock.iso_hc e m (head_hc G.ar)
    (L.tag _),HeadClock.iso_vl e m w (SetTree.Build.Relative.constructible G.ar),
    L.noEnum G.low a⟩

def placed : RankTransfer.Placement (H G) B.pred (Arithmetic.Reals B) := by
  letI := B.num
  letI := B.real
  exact (copy G).placement (Weak.Finite.plain (M:=B) (n:=0) Fin.elim0 G)

#print axioms copy
#print axioms ground
#print axioms placed
end
end GapStudy.GapNext.Rich

