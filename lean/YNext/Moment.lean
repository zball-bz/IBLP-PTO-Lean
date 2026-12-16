import YNext.Pad

/-! Time for a 02 label (owner, band, local digit, slot). Use one
old phase, then two phases per band at the top owner. Top digits
and ordinary digits remain different, even in a nonstandard model. -/
namespace YNext.Inside.Clock
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical (Axis)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}

variable {i j k l : ℕ}


structure Moment (B : Case n) (m : ℕ) where
  owner : Ord B
  band : Fin m
  digit : Ord B
  slot : Fin 3
  below : digit≤owner

namespace Moment
variable {a b t : Moment B m}

def Lt (a b : Moment B m) :=
  a.owner<b.owner ∨ a.owner=b.owner ∧
    (a.band<b.band ∨ a.band=b.band ∧
      (a.digit<b.digit ∨ a.digit=b.digit ∧ a.slot<b.slot))

theorem total (a b : Moment B m) : a.Lt b ∨ a=b ∨ b.Lt a := by
  rcases lt_trichotomy a.owner b.owner with l|e|l
  · exact .inl (.inl l)
  · rcases lt_trichotomy a.band b.band with k|u|k
    · exact .inl (.inr ⟨e,.inl k⟩)
    · rcases lt_trichotomy a.digit b.digit with i|v|i
      · exact .inl (.inr ⟨e,.inr ⟨u,.inl i⟩⟩)
      · rcases lt_trichotomy a.slot b.slot with i|g|i
        · exact .inl (.inr ⟨e,.inr ⟨u,.inr ⟨v,i⟩⟩⟩)
        · right;left;cases a;cases b;congr
        exact .inr (.inr (.inr ⟨e.symm,.inr ⟨u.symm,.inr ⟨v.symm,i⟩⟩⟩))
      exact .inr (.inr (.inr ⟨e.symm,.inr ⟨u.symm,.inl i⟩⟩))
    exact .inr (.inr (.inr ⟨e.symm,.inl k⟩))
  exact .inr (.inr (.inl l))

def count (m : ℕ) := 2*m+1
def prior (m : ℕ) : Fin (count m) := ⟨0,by unfold count;omega⟩
def moving (k : Fin m) : Fin (count m) := ⟨2*k.val+1,by unfold count;omega⟩
def fixed (k : Fin m) : Fin (count m) := ⟨2*k.val+2,by unfold count;omega⟩

def time (a : Moment B m) : Tick B (count m) :=
  if e : a.owner<brim B then
    (prior m, localTime B ⟨a.owner,e⟩ a.band ⟨a.digit,a.below.trans_lt e⟩ a.slot)
  else if f : a.digit<brim B then
    (moving a.band,pairTime B ⟨a.digit,f⟩ a.slot)
  else (fixed a.band,small B a.slot.val)

theorem early (e : a.owner<brim B) :
    a.time=(prior m, localTime B ⟨a.owner,e⟩ a.band ⟨a.digit,a.below.trans_lt e⟩ a.slot) :=
  dif_pos e

theorem mobile (e : a.owner=brim B) (f : a.digit<brim B) :
    a.time=(moving a.band,pairTime B ⟨a.digit,f⟩ a.slot) := by
  rw [time,dif_neg e.not_lt,dif_pos f]

theorem terminal (e : a.owner=brim B) (f : a.digit=brim B) :
    a.time=(fixed a.band,small B a.slot.val) := by
  rw [time,dif_neg e.not_lt,dif_neg f.not_lt]

theorem width (e : a.owner=brim B) :
    2*a.band.val+1≤a.time.1.val ∧ a.time.1.val≤2*a.band.val+2 := by
  rcases (Canonical.le_height B.H a.digit).lt_or_eq with f|f
  · rw [mobile e f];simp [moving]
  rw [terminal e f];simp [fixed]

theorem strict (p : a.Lt b) : Before a.time b.time := by
  have le : a.owner≤b.owner := le_of_lt_or_eq (p.imp_right And.left)
  rcases (Canonical.le_height B.H b.owner).lt_or_eq with e|e
  · rw [early e,early (le.trans_lt e)]
    right;refine ⟨rfl,local_before (show (⟨a.digit,a.below.trans_lt (le.trans_lt e)⟩ : Stage B)
      ≤ ⟨a.owner,le.trans_lt e⟩ from a.below) ?_⟩
    exact p.imp (fun h => h) (fun w => ⟨Subtype.ext w.1,w.2.imp id
      (fun u => ⟨u.1,u.2.imp (fun h => h) (fun z => ⟨Subtype.ext z.1,z.2⟩)⟩)⟩)
  rcases p with l|⟨u,q⟩
  · left;rw [early (l.trans_eq e)]
    exact (show prior m<b.time.1 by apply Fin.lt_def.mpr;have:=width e;unfold prior;dsimp;omega)
  have z := u.trans e
  rcases q with l|⟨q,h⟩
  · left;apply Fin.lt_def.mpr
    have := width e;have := width z;change a.band.val<b.band.val at l;omega
  have d : a.digit≤b.digit := le_of_lt_or_eq (h.imp_right And.left)
  rcases (Canonical.le_height B.H b.digit).lt_or_eq with f|f
  · rw [mobile e f,mobile z (d.trans_lt f)]
    right;refine ⟨congrArg moving q,pair_before ?_⟩
    exact h.imp (fun y => y) (fun x => ⟨Subtype.ext x.1,x.2⟩)
  rw [terminal e f]
  rcases h with l|⟨c,d⟩
  · left;rw [mobile z (l.trans_eq f),q]
    exact (show moving b.band<fixed b.band by apply Fin.lt_def.mpr;simp [moving,fixed])
  rw [terminal z (c.trans f)]
  exact .inr ⟨congrArg fixed q,small_strict B d⟩

theorem injective (e : a.time=b.time) : a=b := by
  rcases total a b with l|l|l
  · exact (Before.irrefl _ (e ▸ strict l)).elim
  · exact l
  exact (Before.irrefl _ (e.symm ▸ strict l)).elim

theorem reflect (v : Before a.time b.time) : a.Lt b := by
  rcases total a b with l|l|l
  · exact l
  · subst b;exact (Before.irrefl _ v).elim
  exact (Before.irrefl _ (v.trans (strict l))).elim

end Moment

#print axioms Moment.strict
#print axioms Moment.injective
end
end YNext.Inside.Clock
