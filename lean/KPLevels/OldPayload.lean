import KPLevels.WeakIntoReal
import Strong.Lower

/-! Each old item has a constructible real presentation. Its
countable transitive cover and enumerating relation are chosen
inside L. A graph of membership in that enumeration is then a
constructible real even though the ambient domain can be larger. -/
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
open SetTree (Obj mem num omega)
open SetTree.Build
variable {a f : Obj G.ar}

def presented (G : Ground B) {a f : Obj G.ar} (t : SetTree.Build.Trans a)
    (k : Graph.Surj (SetTree.V G.ar) f (omega G.ar) a) : Enumeration B G.ar where
  read i x := Graph.Entry (SetTree.V G.ar) f (num G.ar i) x
  test := by
    intro X Γ i x p q
    exact Simple.of_old ((SetTree.Expr.const _ f).entry (SetTree.Expr.num G.ar (Γ:=Γ.old) p) q)
  single := fun p q => k.1.single p q
  down := by
    intro i x y v e
    have m := t _ ((k.2 _).mpr ⟨_,v⟩) _ e
    obtain ⟨z,r⟩ := (k.2 _).mp m
    obtain ⟨j,rfl⟩ := (SetTree.numbers _ _).mp (k.1.domain r)
    exact ⟨j,r⟩

def PresentedBit (G : Ground B) (f a z : Obj G.ar) :=
  ∃ i, mem i (omega G.ar) ∧ ∃ j, mem j (omega G.ar) ∧ Inner.Count.pair i j z ∧
    ∃ x, mem x a ∧ ∃y, mem y a ∧ Graph.Entry (SetTree.V G.ar) f i x ∧
      Graph.Entry (SetTree.V G.ar) f j y ∧ mem x y

theorem presented_def (u : L f) (v : L a) :
    Relative.Unary (PresentedBit G f a) := by
  intro X Γ z t
  unfold PresentedBit
  refine Relative.exMem (Relative.Term.const (omega_L _)) ?_
  intro Y Δ π m i h
  refine Relative.exMem (Relative.Term.const (omega_L _)) ?_
  intro Z Θ ρ n j e
  refine (Inner.Count.pair_def (h.comp n) e (t.comp (m.trans n))).and
    (Relative.exMem (.const v) ?_)
  intro W Ψ σ l x p
  refine Relative.exMem (.const v) ?_
  intro T Ω μ r y q
  exact (Relative.Def.entry (.const u) (h.comp (n.trans (l.trans r))) (p.comp r)).and
    ((Relative.Def.entry (.const u) (e.comp (l.trans r)) q).and (Relative.Def.mem (p.comp r) q))

theorem presented_read (t : SetTree.Build.Trans a)
    (k : Graph.Surj (SetTree.V G.ar) f (omega G.ar) a) (z : B.N) :
    PresentedBit G f a (num G.ar z) ↔
      ∃i j, G.pack i j=z ∧ (presented G t k).edge i j := by
  constructor
  · rintro ⟨i,t0,j,u,e,x,_,y,_,p,q,l⟩
    obtain ⟨m,rfl⟩ := (SetTree.numbers _ _).mp t0
    obtain ⟨n,rfl⟩ := (SetTree.numbers _ _).mp u
    exact ⟨m,n,(Inner.Count.pair_eq _ _ _ _).mp e,_,_,p,q,l⟩
  rintro ⟨i,j,e,x,y,p,q,l⟩
  exact ⟨_,(SetTree.numbers _ _).mpr ⟨_,rfl⟩,_,(SetTree.numbers _ _).mpr ⟨_,rfl⟩,
    (Inner.Count.pair_eq _ _ _ _).mpr e,x,(k.2 _).mpr ⟨_,p⟩,y,(k.2 _).mpr ⟨_,q⟩,p,q,l⟩

theorem old_payload (z : Item G) : ∃x, G.C x ∧ Payload G x z := by
  have h := (covers G (image G z)).mpr ⟨z,rfl⟩
  obtain ⟨a,v,t,m,s⟩ := h
  obtain ⟨f,u,k⟩ := s.surj v ⟨_,m⟩
  let C := presented G t k
  obtain ⟨g,e⟩ := C.graph G.low
  obtain ⟨i,w⟩ := (k.2 _).mp m
  obtain ⟨j,rfl⟩ := (SetTree.numbers _ _).mp (k.1.domain w)
  have q := C.agree G.low e j (image G z) w
  obtain ⟨r,p⟩ := (oldReal_faithful B).2 g.rel
  have v0 (i j) : B.lower (G.pack i j) r ↔ C.edge i j := by
    have l : (oldReal B r).val (G.pack i j) ↔ C.edge i j := by
      rw [p];exact e i j
    exact l
  have rc : G.C r := by
    refine G.constructible (presented_def u v) ?_
    intro x
    rw [presented_read t k]
    constructor
    · intro l
      obtain ⟨i,j,f⟩ : ∃i j, G.pack i j=x := ⟨_,_,G.ar.raw.pair_unpair x⟩
      exact ⟨_,_,f,(v0 _ _).mp (by rw [f];exact l)⟩
    rintro ⟨i,j,rfl,l⟩
    exact (v0 _ _).mpr l
  refine ⟨Weak.address G j r,G.c_pair (G.c_num j) rc,r,j,?_⟩
  obtain ⟨_,h⟩ := g
  dsimp at p
  subst_vars
  exact ⟨h,rfl,q⟩

#print axioms old_payload
end
end GapStudy.GapNext.Rich
