import Strong.Tickets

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
variable {I E J L y : B.R} {i j k n : B.N} {p q u v : O (H G)} {f g : Item G}


def NamedIndex (G : Ground B) (p : O (H G)) (f : Item G) (i : B.N) (x : O (H G)) :=
  x < p ∧ Ticket G f i x
def HasIndex (G : Ground B) (p : O (H G)) (f : Item G) (i : B.N) :=
  ∃ x, NamedIndex G p f i x
def Precedes (G : Ground B) (p : O (H G)) (f : Item G) (i j : B.N) :=
  ∃ x y, NamedIndex G p f i x ∧ NamedIndex G p f j y ∧ x<y

structure Shows (G : Ground B) (p : O (H G)) (I E : B.R) (f : Item G) : Prop where
  full : ∀ x, x<p → ∃ i, Ticket G f i x
  dom : ∀ i, B.lower i I ↔ HasIndex G p f i
  cmp : ∀ i j, Weak.Before G E i j ↔ Precedes G p f i j

def AtOrdinal (G : Ground B) (p : O (H G)) (I E : B.R) := ∃ f, Shows G p I E f

theorem lt_low {p q : X → O (H G)} (t : VisibleO G Γ p) (u : VisibleO G Γ q) :
    Simple Γ (fun x => p x<q x) := belongs t u
theorem ord_comp {p : X → O (H G)} (t : VisibleO G Γ p) (e : Map Δ Γ π) :
    VisibleO G Δ (p ∘ π) := carry (f:=obj (H G) ∘ p) (π:=π) t e

theorem index_low {p x : X → O (H G)} {f : X → Item G} {i : X → B.N}
    (a : VisibleO G Γ p) (u : Known G Γ f) (t : Term Γ.num i) (w : VisibleO G Γ x) :
    Simple Γ (fun y => NamedIndex G (p y) (f y) (i y) (x y)) :=
  (lt_low w a).and (ticket_low u t w)

theorem domain_low {p : X → O (H G)} {f : X → Item G} {i : X → B.N}
    (a : VisibleO G Γ p) (u : Known G Γ f) (t : Term Γ.num i) :
    Simple Γ (fun y => HasIndex G (p y) (f y) (i y)) :=
  exOrd fun _ e _ v => index_low (ord_comp a e) (carry u e) (e.num t) v

theorem comparison_low {p : X → O (H G)} {f : X → Item G} {i j : X → B.N}
    (a : VisibleO G Γ p) (u : Known G Γ f) (t : Term Γ.num i) (w : Term Γ.num j) :
    Simple Γ (fun y => Precedes G (p y) (f y) (i y) (j y)) := by
  refine exOrd (G:=G) ?_
  intro Y Δ π m x l
  refine exOrd (G:=G) ?_
  intro Z Θ ρ g y k
  have r := m.trans g
  have b := ord_comp l g
  exact (index_low (ord_comp a r) (carry u r) (r.num t) b).and
    ((index_low (ord_comp a r) (carry u r) (r.num w) k).and (lt_low b k))

theorem name_low {p : X → O (H G)} {I E : X → B.R}
    (a : VisibleO G Γ p) (u : Term Γ.real I) (t : Term Γ.real E) :
    Simple Γ (fun y => AtOrdinal G (p y) (I y) (E y)) := by
  refine exOld (G:=G) ?_
  intro Y Δ π m f r
  have e : Simple Δ (fun y => ∀ x, x<p (π y) → ∃ i, Ticket G (f y) i x) := by
    refine allOrd ?_
    intro Z Θ ρ k x l
    refine (lt_low l (ord_comp a (m.trans k))).imp (exN ?_)
    intro W Ψ σ g i b
    exact ticket_low (carry r (k.trans g)) b (ord_comp l g)
  have w : Simple Δ (fun y => ∀ i, B.lower i (I (π y)) ↔ HasIndex G (p (π y)) (f y) i) :=
    allN fun _ k _ b => (Simple.mem b ((m.trans k).real u)).iff
      (domain_low (ord_comp a (m.trans k)) (carry r k) b)
  have c : Simple Δ (fun y => ∀ i j, Weak.Before G (E (π y)) i j ↔
      Precedes G (p (π y)) (f y) i j) := by
    refine allN ?_
    intro Z Θ ρ k i b
    refine allN ?_
    intro W Ψ σ n j v
    exact (G.bits ((m.trans (k.trans n)).real t) (n.num b) v).iff
      (comparison_low (ord_comp a (m.trans (k.trans n))) (carry r (k.trans n)) (n.num b) v)
  exact (e.and (w.and c)).congr fun _ => ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.full,h.dom,h.cmp⟩⟩

#print axioms name_low

end
end GapStudy.GapNext.Rich
