import GapNext.WeakExact

namespace GapStudy.GapNext.Strong
open ThreeSort ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open Weak (Before)
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}


/-! One fixed clock for all the countable order types at once.
A stage is a pair of reals (domain, comparison). A single family
contains the answers at all valid presentations. Codes for the
same order type can have different outputs but cannot read one
another's outputs. -/
variable (B : Local.Ground M)

def Hits (J L f : M.R) (c i y : M.N) :=
  M.lower y J ∧ Before B L y c ∧ Before B f i y

def Cut (I E J L : M.R) :=
  ∃ c, M.lower c J ∧ ∃ f,
    (∀ i, M.lower i I → ∃ y, Hits B J L f c i y) ∧
    (∀ y, M.lower y J → Before B L y c → ∃ i, M.lower i I ∧ Before B f i y) ∧
    (∀ i, M.lower i I → ∀ y, Hits B J L f c i y →
      ∀ j, M.lower j I → ∀ z, Hits B J L f c j z →
        (i=j ↔ y=z) ∧ (Before B E i j ↔ Before B L y z))

def Earlier (I E J L : M.R) := Weak.Clock B I E ∧ Cut B I E J L
noncomputable def address (I E x : M.R) := B.pair I (B.pair E x)
def Bit (F : M.F) (I E x : M.R) := M.upper (address B I E x) F

def Restricts (F : M.F) (J L : M.R) (G : M.F) :=
  ∀ z, M.upper z G ↔ M.upper z F ∧
    ∃ I E, Earlier B I E J L ∧ ∃ x, address B I E x=z

def input (ρ : ThreeSort.Env M) (I E x : M.R) (g : M.F) :=
  (((ρ.top g).bind .real E).bind .real I).bind .real x

def Solution (p : Low) (ρ : ThreeSort.Env M) (F : M.F) :=
  ∀ I E : M.R, Weak.Clock B I E → ∃ G, Restricts B F I E G ∧
    ∀ x, Bit B F I E x ↔ p.eval (input ρ I E x G)

def Scheme := ∀ (p : Low) (ρ : ThreeSort.Env M), ∃ F, Solution B p ρ F

theorem inject {I E x J L y : M.R} (e : address B I E x=address B J L y) :
    I=J ∧ E=L ∧ x=y := ⟨(B.pair_eq e).1,B.pair_eq (B.pair_eq e).2⟩

variable {B} {I E J L : M.R} {F G T : M.F} {x : M.R}
theorem Restricts.read (h : Restricts B F J L G) :
    Bit B G I E x ↔ Bit B F I E x ∧ Earlier B I E J L := by
  refine (h _).trans (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨k,w,l,z,e⟩
    obtain ⟨rfl,rfl,rfl⟩ := inject _ e
    exact l
  exact fun l => ⟨_,_,l,_,rfl⟩

theorem Restricts.unique (h : Restricts B F J L G) (z : Restricts B F J L T) : G=T :=
  M.fam_ext (fun x => (h x).trans (z x).symm)

#print axioms Restricts.read

end GapStudy.GapNext.Strong
