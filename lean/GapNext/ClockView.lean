import GapNext.Dynamic

/-! A real clock of the three-sorted reduct yields an old-domain
transitive relation with the minimum property. The minimum hypothesis
is tested only on the model's own subsets of its number sort. -/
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
variable (B : Local.Ground (view H))

def Relation (E : RealSort V) (x y : U) :=
  ∃ i j : Num V, i.val=x ∧ j.val=y ∧ Before B E i j

theorem relation_small (w : AllReals V d) (E : RealSort V) :
    HeadClock.Small₂ V (Relation B E) := by
  intro X Γ x y a b
  refine exNum H ?_
  intro Y Δ π c i p
  refine exNum H ?_
  intro Z Θ ρ e j q
  let t := c.trans e
  exact (Def.eq (e.term p) (t.term a)).and ((Def.eq q (t.term b)).and
    (before_small B w E (i':=i ∘ ρ) (j':=j) (e.term p) q))

theorem relation_iff (E : RealSort V) (i j : Num V) :
    Relation B E i.val j.val ↔ Before B E i j := by
  constructor
  · rintro ⟨u,v,p,q,h⟩
    obtain rfl := Subtype.ext p
    obtain rfl := Subtype.ext q
    exact h
  exact fun h => ⟨i,j,rfl,rfl,h⟩

theorem transitive (w : Clock B I E) : TransitiveOn V I.val (Relation B E) := by
  intro i j k a b c p q
  let x : Num V := ⟨i,I.property _ a⟩
  let y : Num V := ⟨j,I.property _ b⟩
  let z : Num V := ⟨k,I.property _ c⟩
  exact (relation_iff B E x z).mpr (w.2.1 x y z a b c
    ((relation_iff B E x y).mp p) ((relation_iff B E y z).mp q))

theorem minima (w : Clock B I E) : Minima V I.val (Relation B E) := by
  rintro a b ⟨x,m⟩
  let X : RealSort V := ⟨a,fun z h => I.property z (b z h)⟩
  let u : Num V := ⟨x,X.property _ m⟩
  obtain ⟨i,_,l,h⟩ := w.2.2.2 X ⟨u,b x m,m⟩
  refine ⟨i.val,l,?_⟩
  intro y n e
  let j : Num V := ⟨y,X.property _ n⟩
  exact h j (b _ n) ((relation_iff B E j i).mp e) n

def Chosen (I : RealSort V) (accept : Num V → Prop) (g : U) (z : RealSort V) :=
  ∃ j : Num V, Mem V j.val I.val ∧ accept j ∧
    ∃ x : RealSort V, address B j x = z ∧ Graph.Entry V g j.val x.val

theorem chosen_small (w : AllReals V d) (I : RealSort V) {T : X → Num V → Prop}
    (step : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
       ∀ i : Y → Num V, Term Δ (fun y => (i y).val) → Def V Δ (fun y => T (π y) (i y)))
    (t : Term Γ g') (a : Term Γ (fun x => (x' x).val)) :
    Def V Γ (fun y => Chosen B I (T y) (g' y) (x' y)) := by
  refine exNum H ?_
  intro Y Δ π m j h
  refine (Def.mem h (.const I.val)).and ((step _ m j h).and (exReal w ?_))
  intro Z Θ ρ n x l
  let u := m.trans n
  exact (address_small B w (i':=j ∘ ρ) (x':=x) (y':=x' ∘ π ∘ ρ) (n.term h) l (u.term a)).and
    (Def.entry (u.term t) (n.term h) l)

theorem table_exists (w : AllReals V d) (I : RealSort V) (g : U) :
    ∃ F : FamilySort V, ∀ z : RealSort V,
      Mem V z.val F.val ↔ Chosen B I (fun _ => True) g z := by
  refine family_exists H w (chosen_small B w I (T:=fun _ _ => True)
    (x':=id) ?_ (.const g) (.inl rfl))
  intro Y Δ π m j h
  exact (Def.eq h h).congr (fun _ => by simp)

theorem past_exists (w : AllReals V d) (I E : RealSort V) (i : Num V) (g : U) :
    ∃ F : FamilySort V, ∀ z : RealSort V,
      Mem V z.val F.val ↔ Chosen B I (fun j => Before B E j i) g z := by
  refine family_exists H w (chosen_small B w I (T:=fun _ j => Before B E j i)
    (x':=id) ?_ (.const g) (.inl rfl))
  intro Y Δ π m j h
  exact before_small B w E (i':=j) (j':=fun _ => i) h (.const i.val)

noncomputable def past (w : AllReals V d) (I E : RealSort V) (i : Num V) (g : U) :=
  (past_exists B w I E i g).choose

theorem past_read (w : AllReals V d) (I E : RealSort V) (i : Num V) (g : U) (z : RealSort V) :
    Mem V z.val (past B w I E i g).val ↔ Chosen B I (fun j => Before B E j i) g z :=
  (past_exists B w I E i g).choose_spec z

theorem past_def (w : AllReals V d) (I E : RealSort V)
    (p : Term Γ (fun x => (i' x).val)) (t : Term Γ g') :
    Readable Γ (fun x => past B w I E (i' x) (g' x)) := by
  intro Y Δ π m r a
  have s : Def V Δ (fun y => Chosen B I (fun j => Before B E j (i' (π y))) (g' (π y)) (r y)) := by
    refine chosen_small B w I (T:=fun y j => Before B E j (i' (π y))) (x':=r) ?_ (m.term t) a
    intro Z Θ ρ n j h
    exact before_small B w E (i':=j) (j':=i' ∘ π ∘ ρ) h ((m.trans n).term p)
  exact s.congr (fun _ => (past_read B w I E _ _ _).symm)

#print axioms minima
#print axioms past_def
end GapStudy.GapNext.Weak

