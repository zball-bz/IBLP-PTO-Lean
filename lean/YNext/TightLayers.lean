import YNext.TightCross

/-! Saturation under old pairing and adjunction, by an internal
number of operations. The resulting closure is itself an old set. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}

open YNext.Inside.Inner (Unary Relation)
variable {p₀ q₀ r₀ : B.O}


theorem appendAt (g : B.O) (i : B.N) (f : B.O) :
    ∃ h, natAt h i=f ∧ ∀ j, j< i → natAt h j=natAt g j := by
  let M := fun j => if j< i then natAt g j else f
  have v : CanWrite (fun _ => True) M := by
    intro Y Γ x u a b
    have c : Def B.H Γ (fun z => True ∧ 
        ((x z< i ∧ natAt g (x z)=u z) ∨ (¬x z< i ∧ f=u z))) := by inside_form
    exact c.congr fun z => by unfold M;split <;> simp_all only [not_false_eq_true,
      true_and,false_and,or_false,false_or,not_true_eq_false]
  obtain ⟨h,p⟩ := v.partialTable (B.raw.S i)
  have r (j) (e : j≤ i) := p.fetch ⟨(lt_next B.A _ _).mpr e,trivial⟩
  exact ⟨h,(r _ le_rfl).trans (if_neg (lt_irrefl _)),fun j l => (r _ l.le).trans (if_pos l)⟩

def Orbit (s : B.O) (i : B.N) (f : B.O) :=
  natAt f 0=s ∧ ∀ j, j< i → Widen (natAt f j) (natAt f (j+1))
def Layer (s : B.O) (i : B.N) (t : B.O) := ∃ f, Orbit s i f ∧ natAt f i=t

theorem view_Orbit (p : Object B Γ u) (q : Number B Γ x) (t : Object B Γ v) :
    Def B.H Γ (fun z => Orbit (u z) (x z) (v z)) := by unfold Orbit;inside_form
theorem view_Layer (p : Object B Γ u) (q : Number B Γ x) (t : Object B Γ v) :
    Def B.H Γ (fun z => Layer (u z) (x z) (v z)) := by unfold Layer;inside_form

theorem Layer.initial (s : B.O) : Layer s 0 s := by
  obtain ⟨f,h,_⟩ := appendAt s 0 s
  exact ⟨f,⟨h,fun _ e => (e.not_ge (zero_bound B.A _)).elim⟩,h⟩

theorem Layer.next (h : Layer s i d) (p : Widen d l) : Layer s (i+1) l := by
  obtain ⟨f,⟨a,b⟩,rfl⟩ := h
  obtain ⟨g,t,v⟩ := appendAt f (i+1) l
  refine ⟨g,⟨(v _ (lt_succ.mpr (zero_bound B.A _))).trans a,?_⟩,t⟩
  intro j e
  rw [v j e]
  rcases (lt_succ.mp e).eq_or_lt with rfl|l
  · rw [t];exact p
  rw [v _ (add_lt_add_left l 1)];exact b j l

theorem layers (s : B.O) : ∀ i, ∃ d, Layer s i d := by
  have p : Def B.H {Case.Val B} (fun i => ∃ d, Layer s i d) := by
    have h := selfN B;inside_form
  apply Case.walk _ p.forget
  · exact ⟨_,Layer.initial s⟩
  rintro i ⟨d,q⟩
  obtain ⟨l,r⟩ := widen d
  rw [←add_one]
  exact ⟨l,q.next r⟩

theorem Layer.unique (a : Layer s i d) (b : Layer s i l) : d=l := by
  obtain ⟨f,⟨p,u⟩,rfl⟩ := a
  obtain ⟨g,⟨q,v⟩,rfl⟩ := b
  have d : Def B.H {Case.Val B} (fun j => j≤ i → natAt f j=natAt g j) := by
    have k := selfN B; inside_form
  refine Case.walk _ d.forget (fun _ => p.trans q.symm) ?_ i le_rfl
  intro j h
  rw [←add_one]
  intro e
  have t := succ_le.mp e
  exact (u j t).unique (by rw [h t.le];exact v j t)

theorem Layer.monotone (a : Layer s i d) (b : Layer s j l) (e : i≤j) (m : Mem B.rel h d) :
    Mem B.rel h l := by
  obtain ⟨g,⟨q,v⟩,rfl⟩ := b
  have x : Layer s i (natAt g i) := ⟨g,⟨q,fun k p => v k (p.trans_le e)⟩,rfl⟩
  have d₀ : Def B.H {Case.Val B} (fun k => i≤k → k≤j → Mem B.rel h (natAt g k)) := by
    have y := selfN B;inside_form
  refine Case.walk _ d₀.forget ?_ ?_ j e le_rfl
  · intro t _
    rw [←le_antisymm t (zero_bound B.A _),←a.unique x];exact m
  intro k ih
  rw [←add_one]
  intro t p
  rcases t.eq_or_lt with h|h
  · rw [←h,←a.unique x];exact m
  exact (v k (succ_le.mp p)).includes (ih (lt_succ.mp h) (succ_le.mp p).le)

theorem tower_set (s : B.O) :
    ∃ d, ∀ y, Mem B.rel y d ↔ ∃ i u, Layer s i u ∧ Mem B.rel y u := by
  let F := fun x y => ∃ i, B.number i=x ∧ Layer s i y
  have w : Relation B F := by intro Y Γ x y h q;unfold F;inside_form
  obtain ⟨f,v⟩ := w.replace B.ω (fun x e => by
    obtain ⟨i,rfl⟩ := NatPlus.numbers B.H _ e
    obtain ⟨u,h⟩ := layers s i
    refine ⟨u,fun y => ⟨?_,fun q => ⟨i,rfl,q.symm ▸ h⟩⟩⟩
    rintro ⟨j,l,p⟩
    obtain rfl := OldInduction.old_inj B.H l
    exact p.unique h)
  obtain ⟨d,r⟩ := Parse.Descent.union_obj B.H.model.union f
  refine ⟨d,fun y => (r y).trans ⟨?_,?_⟩⟩
  · rintro ⟨u,e,p⟩
    obtain ⟨_,_,i,_,q⟩ := (v _).mp e
    exact ⟨i,u,q,p⟩
  rintro ⟨i,u,h,p⟩
  exact ⟨u,(v u).mpr ⟨_,NatPlus.mem B.H i,i,rfl,h⟩,p⟩

#print axioms tower_set
end
end YNext.Inside.Language
