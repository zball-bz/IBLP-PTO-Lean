import GapNext.FiniteSeparate

/-! The two old-universe closure assertions imply full internal separation and replacement for every external member of the original head schemes. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables
variable {φ : Formula}

structure HeadAt (V : ℕ → U → U → Prop) (b : U) : Prop where
  tag : V 3 b b
  seen : ∀ x, V 9 x x ↔ Mem V x b
  trans : Head.Trans V b

namespace HeadAt
variable (B : HeadAt V b)

def old : Fragment V b (part V) :=
  ⟨⟨Subtype.val,Subtype.val_injective⟩,fun _ _ => Iff.rfl,fun x => (B.seen _).mp x.property,
    fun z m => ⟨⟨z,(B.seen z).mpr m⟩,rfl⟩⟩

include B
theorem old_sub (x : Old V) : PacketTower.Below V x.val b := B.trans _ (B.old.within x)

variable (A : Algebra V) (C : Collect V)
include A C

theorem separate (m : Matrix false φ) (σ : ℕ → Old V) (ζ : ℕ → Old V → Prop) :
    ∃ y, ∀ x, Mem (part V) x y ↔ Mem (part V) x (σ 1) ∧
      φ.Real (part V) (fun _ => True) (update σ 0 x) ζ := by
  letI : Nonempty (Old V) := ⟨σ 0⟩
  obtain ⟨u,p⟩ := B.old.unary A (B.old_sub (σ 1)) σ ζ m
  have e := C.subset b B.tag _ (B.old.within (σ 1)) u fun _ q => ((p _).mp q).1
  refine ⟨⟨u,(B.seen _).mpr e⟩,fun x => ?_⟩
  have z : B.old.back x.val=x := B.old.left x
  have t := p x.val
  simp only [z] at t
  exact t

theorem replace (m : Matrix false φ) (σ : ℕ → Old V) (ζ : ℕ → Old V → Prop)
    (f : ∀ x, Mem (part V) x (σ 2) → ∃ y, ∀ z,
      φ.Real (part V) (fun _ => True) (update (update σ 0 x) 1 z) ζ ↔ z=y) :
    ∃ a, ∀ z, Mem (part V) z a ↔ ∃ x, Mem (part V) x (σ 2) ∧
      φ.Real (part V) (fun _ => True) (update (update σ 0 x) 1 z) ζ := by
  letI : Nonempty (Old V) := ⟨σ 0⟩
  obtain ⟨g,p⟩ := B.old.graph A (B.old_sub (σ 2)) σ ζ m
  have total : Total V (σ 2).val b g := by
    intro x u
    obtain ⟨y,q⟩ := f (B.old.back x) (by
      change Mem V (B.old.emb _) _
      rwa [B.old.right (B.old_sub _ _ u)])
    refine ⟨y.val,B.old.within y,?_⟩
    intro t k
    exact (p x u t k).trans ((q _).trans (B.old.emb.injective.eq_iff.symm.trans
      (by rw [B.old.right k];rfl)))
  obtain ⟨a,l,e⟩ := C.image b B.tag _ (B.old.within (σ 2)) _ total
  refine ⟨⟨a,(B.seen _).mpr l⟩,fun z => ?_⟩
  refine (e z.val).trans ((and_iff_right (B.old.within z)).trans ?_)
  have z' := B.old.left z
  constructor
  · rintro ⟨x,u,q⟩
    have t := (p _ u _ (B.old.within z)).mp q
    rw [z'] at t
    exact ⟨B.old.back x,by change Mem V (B.old.emb _) _;rwa [B.old.right (B.old_sub _ _ u)],t⟩
  rintro ⟨x,u,q⟩
  refine ⟨x.val,u,(p _ u _ (B.old.within z)).mpr ?_⟩
  have x' : B.old.back x.val=x := B.old.left x
  rwa [x',z']

#print axioms replace
end HeadAt
end Tables
end GapStudy.GapNext.Ceiling
