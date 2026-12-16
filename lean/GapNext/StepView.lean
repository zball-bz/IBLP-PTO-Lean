import GapNext.ClockView

/-! The real parameter history represented by an arbitrary graph of
ordered pairs. Invalid addresses never contribute to the restricted
family, so any two extensions of the same earlier rows agree. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

open OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.BoundedDef GapStudy.Joint
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {d f g a b x y : U}
    {i' j' : X → Num V} {x' y' : X → RealSort V} {g' : X → U}
    {I E : RealSort V} {r : ThreeSort.Env (view H)} {i j : Num V}
variable (B : Local.Ground (view H)) (w : AllReals V d)
    (I E : RealSort V) (p : Low) (σ : ThreeSort.Env (view H))

theorem inputs (a : Term Γ (fun x => (i' x).val)) (b : Term Γ (fun x => (x' x).val))
    (s : Term Γ g') :
    Dynamic Γ (fun x => input σ (i' x) (x' x) (past B w I E (i' x) (g' x))) := by
  constructor
  · rintro (_|n)
    · exact a
    exact Term.const (σ.n n).val
  · rintro (_|n)
    · exact b
    exact Term.const (σ.r n).val
  rintro (_|n)
  · exact past_def B w I E (i':=i') a s
  exact fun _ _ _ t => Def.mem t (.const (σ.f n).val)

def perform (u v g : U) :=
  ∃ i : Num V, ∃ x : RealSort V, i.val=u ∧ x.val=v ∧
    p.eval (input σ i x (past B w I E i g))

theorem small : Small₃ V (perform B w I E p σ) := by
  intro X Γ u v g a b c
  refine exNum H ?_
  intro Y Δ π m i l
  refine exReal w ?_
  intro Z Θ ρ n x h
  let s := m.trans n
  exact (Def.eq (n.term l) (s.term a)).and ((Def.eq h (s.term b)).and
    (bounded w p (inputs B w I E σ (i':=i ∘ ρ) (x':=x) (n.term l) h (s.term c))))

theorem perform_iff (i : Num V) (x : RealSort V) (g : U) :
    perform B w I E p σ i.val x.val g ↔ p.eval (input σ i x (past B w I E i g)) := by
  constructor
  · rintro ⟨j,y,e,l,t⟩
    obtain rfl := Subtype.ext e
    obtain rfl := Subtype.ext l
    exact t
  exact fun t => ⟨i,x,rfl,rfl,t⟩

theorem past_unique (i : Num V)
    (t : ∀ j, Mem V j I.val → Relation B E j i.val →
      ∀ y, Mem V y d → (Graph.Entry V f j y ↔ Graph.Entry V g j y)) :
    past B w I E i f = past B w I E i g := by
  apply (view H).fam_ext
  intro z
  refine (past_read B w I E i f z).trans (Iff.trans ?_ (past_read B w I E i g z).symm)
  apply exists_congr
  intro j
  refine and_congr_right fun u => and_congr_right fun v => exists_congr fun y => ?_
  exact and_congr Iff.rfl (t _ u ((relation_iff B E j i).mpr v) _ ((w _).mpr y.property))

theorem depends : Causal V I.val d (Relation B E) (perform B w I E p σ) := by
  intro u a v b f g old
  let i : Num V := ⟨u,I.property _ a⟩
  let x : RealSort V := ⟨v,(w _).mp b⟩
  exact (perform_iff B w I E p σ i x f).trans (by
    rw [past_unique B w I E i old]
    exact (perform_iff B w I E p σ i x g).symm)

theorem correct (g : U) (F : FamilySort V)
    (s : ∀ z : RealSort V, Mem V z.val F.val ↔ Chosen B I (fun _ => True) g z)
    (i : Num V) (m : Mem V i.val I.val) (x : RealSort V) :
    Bit B F i x ↔ Graph.Entry V g i.val x.val := by
  refine (s (address B i x)).trans ?_
  constructor
  · rintro ⟨j,_,_,y,l,h⟩
    obtain ⟨rfl,rfl⟩ := inject B l
    exact h
  exact fun h => ⟨i,m,trivial,x,rfl,h⟩

theorem restrict (g : U) (F : FamilySort V)
    (s : ∀ z : RealSort V, Mem V z.val F.val ↔ Chosen B I (fun _ => True) g z)
    (i : Num V) :
    Restricts B I E F i (past B w I E i g) := by
  intro z
  refine (past_read B w I E i g z).trans ?_
  constructor
  · rintro ⟨j,m,e,x,c,h⟩
    exact ⟨(s z).mpr ⟨j,m,trivial,x,c,h⟩,j,m,e,x,c⟩
  rintro ⟨l,j,m,e,x,c⟩
  obtain ⟨u,_,_,y,v,z'⟩ := (s z).mp l
  obtain ⟨rfl,rfl⟩ := inject B (v.trans c.symm)
  exact ⟨_,m,e,_,c,z'⟩

#print axioms small
#print axioms depends
#print axioms restrict
end GapStudy.GapNext.Weak

