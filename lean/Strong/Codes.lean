import Strong.Index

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


/-! A clock at any old ordinal. A single ordinal at a time is
used and the resulting real names are not chosen simultaneously. -/
theorem at_all (G : Ground B) (s : SetTree.Build.Relative.Tall G.ar) (p : O (H G)) :
    ∃ I E, AtOrdinal G p I E := by
  obtain ⟨b,l⟩ := Windowed.cofinal (ground G s) p
  obtain ⟨L⟩ := listing G s b
  have u {Y : Type} {Δ : Ctx B Y} : VisibleO G Δ (fun _ => p) := literal _
  have c : ∀ x, x<p → ∃ i, Ticket G L.f i x := by
    intro x h;obtain ⟨i,m⟩ := L.complete x (h.trans l)
    exact ⟨i,L.ticket m⟩
  obtain ⟨I,f⟩ := (domain_low u (literal L.f) (numId B)).realizeN G.low
  have v : ∀ {X} {Γ : Ctx B X} {i j}, Term Γ.num i → Term Γ.num j →
      Simple Γ (fun z => Precedes G p L.f (i z) (j z)) :=
    fun a b => comparison_low u (literal _) a b
  obtain ⟨E,e⟩ := G.of_bits (P:=Precedes G p L.f) v
  exact ⟨I,E,L.f,c,f,fun i j => (G.col_mem E i j).symm.trans (e i j)⟩

namespace Shows
variable (a0 : Shows G p I E f)
include a0

theorem atIndex (x : NamedIndex G p f i u) : B.lower i I :=
  (a0.dom i).mpr ⟨_,x⟩

theorem covers (l : u<p) : ∃ i, NamedIndex G p f i u := by
  obtain ⟨i,t⟩ := a0.full _ l
  exact ⟨i,l,t⟩

theorem edge (x : NamedIndex G p f i u) (y : NamedIndex G p f j v) :
    Weak.Before G E i j ↔ u<v := by
  rw [a0.cmp]
  constructor
  · rintro ⟨x',y',a,b,e⟩
    rwa [a.2.single x.2,b.2.single y.2] at e
  exact fun e => ⟨_,_,x,y,e⟩

theorem minimum (Z : B.R) (t : ∃ i, B.lower i I ∧ B.lower i Z) :
    ∃ i, B.lower i I ∧ B.lower i Z ∧
      ∀ j, B.lower j I → Weak.Before G E j i → ¬ B.lower j Z := by
  let R := fun x => ∃ i, NamedIndex G p f i x ∧ B.lower i Z
  have d : ∀ {Y} {Δ : Ctx B Y} (x : Y → O (H G)), VisibleO G Δ x → Simple Δ (R ∘ x) := by
    intro Y Δ x v
    refine exN ?_
    intro W Ψ ρ n i b
    exact (index_low (p:=fun _ => p) (literal _) (literal _) b (ord_comp v n)).and
      (Simple.mem b (Term.const _))
  obtain ⟨i,u,w⟩ := t
  obtain ⟨x,h⟩ := (a0.dom _).mp u
  obtain ⟨z,⟨i,w,e⟩,l⟩ := least_old (R:=R) d ⟨_,_,h,w⟩
  refine ⟨_,a0.atIndex w,e,?_⟩
  intro j a b c
  obtain ⟨y,r⟩ := (a0.dom _).mp a
  exact l y ((a0.edge r w).mp b) ⟨j,r,c⟩

theorem valid : Weak.Clock G I E := by
  refine ⟨?_,?_,?_,a0.minimum⟩
  · intro i h e
    obtain ⟨x,a⟩ := (a0.dom _).mp h
    exact lt_irrefl _ ((a0.edge a a).mp e)
  · intro i j k h m q e r
    obtain ⟨x,a⟩ := (a0.dom _).mp h
    obtain ⟨y,b⟩ := (a0.dom _).mp m
    obtain ⟨z,c⟩ := (a0.dom _).mp q
    exact (a0.edge a c).mpr (((a0.edge a b).mp e).trans ((a0.edge b c).mp r))
  intro i j h m
  obtain ⟨x,a⟩ := (a0.dom _).mp h
  obtain ⟨y,b⟩ := (a0.dom _).mp m
  rcases lt_trichotomy x y with l|rfl|l
  · exact .inl ((a0.edge a b).mpr l)
  · exact .inr (.inl (a.2.unique b.2))
  exact .inr (.inr ((a0.edge b a).mpr l))
end Shows

theorem AtOrdinal.valid (n : AtOrdinal G p I E) : Weak.Clock G I E :=
  let ⟨_,u⟩ := n
  u.valid

#print axioms at_all
#print axioms AtOrdinal.valid

end
end GapStudy.GapNext.Rich
