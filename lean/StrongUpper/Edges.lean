import StrongUpper.Plain

/-! The real comparison code is represented by an actual relation
graph on the old number objects. Its construction uses replacement
on that one real, even when the ambient clock is nonstandard. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}
variable {V : Channel B} {P Q : Claim B}
    {f g : B.O→B.O} {p q : B.O→B.N} {u₀ v₀ : B.O→B.R}
variable (A : Arena B)
variable {r s : Y→B.R} {u₁ v₁ : Y→B.N} {I E : B.R}

theorem pack_test {t : Y→B.N} (a : NTerm B Γ u₁) (b : NTerm B Γ v₁)
    (c : NTerm B Γ t) :
    Def B.H Γ (fun w => A.pack (u₁ w) (v₁ w)=t w) := by
  refine ((on_names Raw.fstIndex c a).and (on_names Raw.sndIndex c b)).congr ?_
  intro w
  change (((model B).pred _ _ _) ∧ ((model B).pred _ _ _)) ↔ _
  erw [A.ar.raw.fst_graph,A.ar.raw.snd_graph]
  exact ⟨by rintro ⟨h,k⟩;erw [h,k];exact A.ar.raw.pair_unpair _,fun e =>
    ⟨by erw [←e];exact (A.ar.raw.left_pair ..).symm,by erw [←e];exact (A.ar.raw.right_pair ..).symm⟩⟩

theorem before_test (f : RTerm B Γ r) (a : NTerm B Γ u₁) (b : NTerm B Γ v₁) :
    Def B.H Γ (fun w => Weak.Before A (r w) (u₁ w) (v₁ w)) := by
  have h : Def B.H Γ (fun w => ∃ t, A.pack (u₁ w) (v₁ w)=t ∧ B.bit t (r w)) := by
    refine on_num ?_
    intro Z Δ π h z v
    exact (pack_test A (u₁:=u₁ ∘ π) (v₁:=v₁ ∘ π) (a.comp _ h) (b.comp _ h) v).and
      (member v (f.comp _ h))
  exact h.congr fun _ => ⟨fun ⟨_,rfl,z⟩ => z,fun z => ⟨_,rfl,z⟩⟩

def edgeValue (z : B.O) :=
  box (B.number (A.ar.raw.left (B.decode z))) (B.number (A.ar.raw.right (B.decode z)))

theorem old_edgeValue : Relation B (fun x y => edgeValue A x=y) := by
  intro Y Γ x y k l
  have a : Def B.H Γ (fun t => ∃ i j, A.pack i j=B.decode (x t) ∧
      box (B.number i) (B.number j)=y t) := by
    refine on_num ?_
    intro Z Δ π v i f
    refine on_num ?_
    intro J Θ ρ w j g
    exact (pack_test A (u₁:=i ∘ ρ) (t:=B.decode ∘ x ∘ π ∘ ρ)
      (f.comp _ w) g (decode_visible (k.comp _ (v.trans w)))).and
      (equal (code_box (f.comp _ w) g) (l.comp _ (v.trans w)))
  refine a.congr ?_
  intro z
  constructor
  · rintro ⟨i,j,e,h⟩
    unfold edgeValue
    erw [←e,A.ar.raw.left_pair,A.ar.raw.right_pair]
    exact h
  exact fun h => ⟨_,_,A.ar.raw.pair_unpair _,h⟩

def EdgeGraph (E : B.R) (g : B.O) :=
  ∀ i j, Graph.Entry B.rel g (B.number i) (B.number j) ↔ Weak.Before A E i j

theorem edgeGraph (E : B.R) : ∃ g, EdgeGraph A E g := by
  obtain ⟨g,m⟩ := (old_edgeValue A).replace E.val (fun _ _ => ⟨_,fun _ => eq_comm⟩)
  refine ⟨g,?_⟩
  intro i j
  constructor
  · rintro ⟨z,w,l⟩
    obtain ⟨x,h,rfl⟩ := (m _).mp w
    obtain ⟨n,rfl⟩ := NatPlus.numbers B.H x (E.property _ h)
    obtain ⟨a,b⟩ := (box_spec _ _).injective l
    have y := OldInduction.old_inj B.H a
    have u := OldInduction.old_inj B.H b
    erw [Scene.decode_eq] at y u
    unfold Weak.Before
    erw [←y,←u];unfold ThreeSort.Local.Ground.pack;erw [A.ar.raw.pair_unpair];exact h
  intro v
  refine ⟨_,(m _).mpr ⟨B.number (A.pack i j),v,rfl⟩,?_⟩
  unfold edgeValue
  erw [Scene.decode_eq,A.ar.raw.left_pair,A.ar.raw.right_pair]
  exact box_spec _ _

theorem minimum {g : B.O} (t : EdgeGraph A E g) (h : Weak.Clock A I E) :
    SetRank.Min B.rel I.val g := by
  rintro s w ⟨x,l⟩
  let S : B.R := ⟨s,fun i m => I.property _ (w i m)⟩
  obtain ⟨i,rfl⟩ := NatPlus.numbers B.H x (S.property _ l)
  obtain ⟨j,_,k,q⟩ := h.2.2.2 S ⟨i,w _ l,l⟩
  refine ⟨_,k,?_⟩
  intro z u r
  obtain ⟨n,rfl⟩ := NatPlus.numbers B.H z (S.property _ u)
  exact q n (w _ u) ((t _ _).mp r) u

#print axioms edgeGraph
#print axioms minimum
end
end GapStudy.GapNext.StrongUpper
