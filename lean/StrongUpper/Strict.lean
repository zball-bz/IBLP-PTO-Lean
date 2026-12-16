import StrongUpper.RankTests

/-! A proper real-coded initial segment has strictly smaller old
ordinal. The two graphs are compared on the old domain by its own
least-disagreement argument. -/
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
variable {A : Arena B} {I E J₀ L : B.R} {h g p : B.O} {i₀ j₀ : B.N}

def Disagree (A : Arena B) (J L F : B.R) (c : B.N) (g h : B.O) (i : B.N) :=
  ∃ y, Strong.Hits A J L F c i y ∧ rank g i≠rank h y

theorem discrepancy (A : Arena B) (J L F : B.R) (c : B.N) (g h : B.O) :
    ∃ X : B.R, ∀ i, B.bit i X ↔ Disagree A J L F c g h i := by
  have u : Unary B (fun x => Disagree A J L F c g h (B.decode x)) := by
    intro Y Γ x t
    refine on_num ?_
    intro Z Δ π l i w
    have a : NTerm B Δ (B.decode ∘ x ∘ π) := decode_visible (t.comp _ l)
    have y := hits_test A (s:=fun _ => J) (q:=fun _ => L) (f:=fun _ => F) (c:=fun _ => c)
      (object_const J.val) (object_const L.val) (object_const F.val) (object_const (B.number c)) a w
    exact y.and (equal (code_at (object_const g) a) (code_at (object_const h) w)).neg
  obtain ⟨b,v⟩ := u.separate B.ω
  exact ⟨⟨b,fun _ q => ((v _).mp q).1⟩,fun i =>
    (v _).trans ((and_iff_right (NatPlus.mem _ i)).trans (by rw [Scene.decode_eq]))⟩

theorem Shows.strict (u : Shows A I E p) (v : Shows A J₀ L b)
    (d : Strong.Cut A I E J₀ L) : Mem B.rel p b := by
  obtain ⟨s,g,e,q⟩ := u
  obtain ⟨t,h,a,l⟩ := v
  obtain ⟨c,m,F,r,w,z⟩ := d
  have same (i) (o : B.bit i I) (y) (k : Strong.Hits A J₀ L F c i y) :
      rank g i=rank h y := by
    obtain ⟨X,f⟩ := discrepancy A J₀ L F c g h
    by_contra bad
    obtain ⟨i,src,d,best⟩ := s.2.2.2 X ⟨i,o,(f _).mpr ⟨y,k,bad⟩⟩
    obtain ⟨y,v,diff⟩ := (f _).mp d
    have earlier (j) (j0 : B.bit j I) (edge : Weak.Before A E j i)
        (w) (h0 : Strong.Hits A J₀ L F c j w) : rank g j=rank h w :=
      of_not_not fun no => best j j0 edge ((f _).mpr ⟨w,h0,no⟩)
    apply diff
    apply Image.ext B.H.model
    intro x
    rw [e i src,a y v.1]
    constructor
    · rintro ⟨j,j0,j1,rfl⟩
      obtain ⟨y',d'⟩ := r j j0
      exact ⟨y',d'.1,(z j j0 y' d' i src y v).2.mp j1,(earlier _ j0 j1 _ d').symm⟩
    rintro ⟨y',a',b',rfl⟩
    have y0 := t.2.1 _ _ _ a' v.1 m b' v.2.1
    obtain ⟨j,j0,j1⟩ := w _ a' y0
    have d' : Strong.Hits A J₀ L F c j y' := ⟨a',y0,j1⟩
    have j2 := (z _ j0 _ d' _ src _ v).2.mpr b'
    exact ⟨j,j0,j2,earlier _ j0 j2 _ d'⟩
  have eq : rank h c=p := by
    apply Image.ext B.H.model
    intro x
    rw [a c m,q]
    constructor
    · rintro ⟨y,d,k,rfl⟩
      obtain ⟨i,f,o⟩ := w _ d k
      exact ⟨i,f,same i f _ ⟨d,k,o⟩⟩
    rintro ⟨i,f,rfl⟩
    obtain ⟨y,d⟩ := r _ f
    exact ⟨y,d.1,d.2.1,(same i f y d).symm⟩
  exact (l _).mpr ⟨c,m,eq⟩

#print axioms Shows.strict
end
end GapStudy.GapNext.StrongUpper
