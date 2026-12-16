import RealGap.Theory
import OneYTruth.Gap.EarlyBirth
import OneYTruth.Gap.HullListings

/-! One uniform Skolem step for bounded relations with arbitrary ambient
parameters. The target level contains a witness whenever the head has
one. Only existence of a witness is required, not a collection of all
the witnesses. -/

namespace GapStudy.RealGap.Skolem
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.Canonical OmegaY.PTO.Gap.Thin.HeadClock
open OmegaY.PTO.Gap.Thin.HullClosure OmegaY.PTO.Gap.Thin.HullTriangle
open OmegaY.PTO.Gap.Thin.BoundedDef Function
variable {U X I : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {A : Raw (Tests V)}
    {vl : Constructible Truth.checks (part V)}
    {R : U → U → Prop} {F : I → U → U → Prop}
noncomputable section

abbrev atCut (u : Cut H) : O H := ⟨u.val,u.property.2⟩
def carrier (H : HeadData V) (vl : Constructible Truth.checks (part V)) (u : Cut H) :=
  Early H vl (atCut u)
def Here (H : HeadData V) (vl : Constructible Truth.checks (part V)) (u : Cut H) (x : Old V) :=
  Mem (part V) x (carrier H vl u)

theorem here_def {u : X → Cut H} {b : X → Old V}
    (l : Term Γ (fun x => label (u x))) (m : Term Γ (fun x => (b x).val)) :
    Def V Γ (fun x => Here H vl (u x) (b x)) :=
  early_mem_def H vl (i := fun x => atCut (u x)) l m

theorem here_mono {u v : Cut H} {x : Old V} (l : u ≤ v) (h : Here H vl u x) : Here H vl v x :=
  early_nest H vl (i:=atCut u) (j:=atCut v) l h

theorem higher_than (i : O H) : ∃ u : Cut H, i < atCut u := by
  obtain ⟨c,l,h⟩ := (chart H).lim _ (max_lt (gamma_lt H) i.property)
  obtain ⟨s,t⟩ := max_lt_iff.mp h
  exact ⟨⟨c,s,l⟩,t⟩

theorem covered (x : Old V) : ∃ u : Cut H, Here H vl u x := by
  obtain ⟨u,l⟩ := higher_than (earlyBirth H vl x)
  exact ⟨u,(early_iff H vl x _).mpr l⟩

theorem nonempty (u : Cut H) : ∃ x, Here H vl u x :=
  ⟨_,early_nest H vl (next_le H ((zero_lt_omega H).trans
    (show omega H < atCut u from u.property.1))) (early_empty H vl (HeadClock.zero H))⟩

def Fetch (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (R : U → U → Prop) (x : Old V) (v : Cut H) :=
  (∃ y : Old V, R x.val y.val) → ∃ y : Old V, Here H vl v y ∧ R x.val y.val

theorem fetch_def (s : Small₂ V R) {x : X → Old V} {v : X → Cut H}
    (m : Term Γ (fun z => (x z).val)) (n : Term Γ (fun z => label (v z))) :
    Def V Γ (fun z => Fetch H vl R (x z) (v z)) := by
  refine Def.imp (exOld H ?_) (exOld H ?_)
  · intro Y Δ π f y b
    exact s (f.term m) b
  intro Y Δ π f y b
  exact (here_def (u:=v ∘ π) (f.term n) b).and (s (f.term m) b)

def Closes (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (R : U → U → Prop) (u v : Cut H) :=
  ∀ x, Here H vl u x → Fetch H vl R x v

theorem closes_def (s : Small₂ V R) {u v : X → Cut H}
    (m : Term Γ (fun z => label (u z))) (n : Term Γ (fun z => label (v z))) :
    Def V Γ (fun z => Closes H vl R (u z) (v z)) := by
  refine allOld H ?_
  intro Y Δ π l x h
  exact (here_def (u:=u ∘ π) (l.term m) h).imp
    (fetch_def s (v:=v ∘ π) h (l.term n))

theorem fetch_mono (x : Old V) : Monotone (Fetch H vl R x) := by
  rintro u v l f p
  obtain ⟨y,h,w⟩ := f p
  exact ⟨y,here_mono l h,w⟩

theorem fetch_possible (x : Old V) : ∃ u, Fetch H vl R x u := by
  obtain ⟨u,p⟩ := covered (H:=H) (vl:=vl) x
  by_cases h : ∃ y : Old V, R x.val y.val
  · obtain ⟨y,g⟩ := h
    obtain ⟨v,t⟩ := covered (H:=H) (vl:=vl) y
    exact ⟨v,fun _ => ⟨y,t,g⟩⟩
  exact ⟨u,fun g => (h g).elim⟩

theorem closes_possible (C : Resources H A) (hc : Graph.HC (part V)) (s : Small₂ V R)
    (u : Cut H) : ∃ v, Closes H vl R u v := by
  obtain ⟨g,b⟩ := hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) (carrier H vl u)
    (nonempty (vl:=vl) u)
  let Q := fun i : Num V => fun v : Cut H =>
    ∀ x : Old V, Graph.Entry V g.val i.val x.val → Fetch H vl R x v
  have d : Def V (up {nat} label) (fun z : Num V × Cut H => Q z.1 z.2) := by
    refine allOld H ?_
    intro Y Δ π f x p
    have t : Term {nat} (nat (V:=V)) := .inl rfl
    exact (Def.entry (Term.const g.val) (f.term (t.fst label)) p).imp
      (fetch_def s (v:=fun z => (π z).2) p (f.term (Term.snd _ _)))
  have r := head_surj_outer H b
  have tot (i : Num V) : ∃ v, Q i v := by
    obtain ⟨x,l,m⟩ := r.1.2 i.val ((H.numbers _).mp i.property)
    let X : Old V := ⟨x,(Image.old_coords H g l).2⟩
    obtain ⟨u,t⟩ := fetch_possible (H:=H) (vl:=vl) (R:=R) X
    refine ⟨u,fun y z => ?_⟩
    have e : y=X := Subtype.ext (m _ z)
    exact e.symm ▸ t
  obtain ⟨v,h⟩ := C.bound Q d tot (fun i _ _ e b x m => fetch_mono x e (b x m))
  refine ⟨v,?_⟩
  intro x mx
  obtain ⟨i,e⟩ := (r.2 x.val).mp mx
  exact h ⟨i,(H.numbers _).mpr (r.1.domain e)⟩ x e

def Grow (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (F : I → U → U → Prop) (u v : Cut H) :=
  u < v ∧ ∀ i, Closes H vl (F i) u v

theorem growth [Fintype I] (C : Resources H A) (hc : Graph.HC (part V))
    (s : ∀ i, Small₂ V (F i)) : Solved H {label} (Grow H vl F) := by
  let a : Term {label} (label (H:=H)) := .inl rfl
  have inc : Solved H {label} (fun x y => x < y) :=
    ⟨cut_lt (f:=Prod.fst) (g:=Prod.snd) (a.fst label) (Term.snd _ _),
      fun _ _ _ l e => e.trans_le l,fun u => by
        obtain ⟨v,e⟩ := higher_than (atCut u)
        exact ⟨v,e⟩⟩
  refine inc.both (Solved.finite (P:=fun u v i => Closes H vl (F i) u v) ?_)
  intro i
  exact ⟨closes_def (s i) (u:=Prod.fst) (v:=Prod.snd) (a.fst label) (Term.snd _ _),
    fun u _ _ l e x h => fetch_mono x l (e x h),closes_possible C hc (s i)⟩

end
#print axioms here_def
#print axioms closes_possible
#print axioms growth
end GapStudy.RealGap.Skolem
