import Strong.Phase

namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
open Reduct Thin Thin.HeadClock
noncomputable section
variable {G : Local.Ground B}
open Windowed NameEval NameEval.Schedule
variable {I E J L y : B.R} {i j k n : B.N} {p q u v : Time G} {z : Item G} {F T : B.F} {r s : ℕ}
attribute [local instance] ordNum


/-! One clock solves a whole new block, with the old table as a
family parameter. A prior query is masked before it can be read. -/
def StampAt (G : Ground B) (r : ℕ) (p : Time G) (I E : B.R) :=
  band G p=nth G (r+1) ∧ AtOrdinal G (placeAt G p) I E

def RowAt (G : Ground B) (r : ℕ) (F : B.F) (p : Time G) (z : Item G) :=
  ∃ I E y, StampAt G r p I E ∧ Payload G y z ∧ Strong.Bit G F I E y

def Write (G : Ground B) (r : ℕ) (U : Rel G) (F : B.F) : Rel G :=
  fun p z => U p z ∨ RowAt G r F p z

def Ask (G : Ground B) (r : ℕ) (U : Rel G) (F : B.F) (I E y : B.R) :=
  ∃ p z, StampAt G r p I E ∧ Payload G y z ∧
    process 0 (base G) p z (OmegaY.PTO.Gap.Uniform.prev (Write G r U F) p)

theorem StampAt.single (a : StampAt G r p I E) (b : StampAt G r q I E) : p=q :=
  place_unique (a.1.trans b.1.symm) (a.2.single b.2)

theorem StampAt.before (a : StampAt G r p I E) (b : StampAt G r q J L) (l : p<q) :
    Strong.Earlier G I E J L :=
  a.2.earlier b.2 (place_strict (a.1.trans b.1.symm) l)

theorem stamp_low {p : X → Time G} {I E : X → B.R}
    (v : Vis G Γ p) (u : Term Γ.real I) (t : Term Γ.real E) (r : ℕ) :
    Simple Γ (fun x => StampAt G r (p x) (I x) (E x)) := by
  refine (band_low v _).and ?_
  have a : Simple Γ (fun x => ∃ z : O (H G), placeAt G (p x)=z ∧
      AtOrdinal G z (I x) (E x)) := by
    refine exOrd ?_
    intro Y Δ π m z w
    exact (place_low (v.comp _ (visible_map G m)) w).and (name_low w (m.real u) (m.real t))
  exact a.congr fun _ => ⟨by rintro ⟨_,rfl,f⟩;exact f,fun t => ⟨_,rfl,t⟩⟩

theorem answer_low {f : X → B.F} {I E x : X → B.R} (G : Ground B)
    (a : Term Γ.fam f) (u : Term Γ.real I) (t : Term Γ.real E) (w : Term Γ.real x) :
    Simple Γ (fun y => Strong.Bit G (f y) (I y) (E y) (x y)) :=
  ((Local.real u).pair G ((Local.real t).pair G (Local.real w))).elem a

theorem row_low {p : X → Time G} {z : X → Item G} {f : X → B.F}
    (v : Vis G Γ p) (w : Obs G Γ z) (a : Term Γ.fam f) (r : ℕ) :
    Simple Γ (fun x => RowAt G r (f x) (p x) (z x)) := by
  refine exR ?_
  intro Y Δ π m I u
  refine exR ?_
  intro Z Θ ρ e E t
  refine exR ?_
  intro W Ψ σ l x k
  have h := (e.trans l).real u
  have j := l.real t
  have y := m.trans (e.trans l)
  exact (stamp_low (v.comp _ (visible_map G y)) h j r).and
    ((payload_low k (carry (unpack w) y)).and (answer_low G (y.fam a) h j k))

theorem new_uniform {U : Rel G} (k : Uniform G U) (F : B.F) (r : ℕ) :
    Uniform G (Write G r U F) :=
  fun a b => (k a b).or (row_low a b (.const _) r)

#print axioms new_uniform

end
end GapStudy.GapNext.Rich
