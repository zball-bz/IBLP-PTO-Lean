import YNext.MultiExchange

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}
variable {δ : Hull.Gate B} {a b c : Ord B}

variable {E : Exchange B} {α β : Y→Ord B}


omit [Dimension B] in
theorem view_Locus (E : Exchange B) (k : Place B Γ α) :
    Def B.H Γ (fun z => E.Locus (α z)) := by unfold Exchange.Locus;vector_form

omit [Dimension B] in
theorem view_swapAxis (E : Exchange B) (k : Place B Γ α) :
    Place B Γ (fun z => E.swapAxis (α z)) := by
  refine makeOrd ?_
  intro J Δ π q v e
  have hv : Place B Δ (fun z => α (π z)) := k.comp π q
  have h : Def B.H Δ (fun z => (α (π z)=E.source ∧ E.target=v z) ∨
      (α (π z)≠E.source ∧ α (π z)=v z)) := by vector_form
  exact h.congr fun z => by unfold Exchange.swapAxis;split <;> simp_all only [ne_eq,
    not_false_eq_true,true_and,false_and,or_false,false_or,not_true_eq_false]


theorem view_Ready (E : Exchange B) (k : Seen B Γ t₁) :
    Def B.H Γ (fun z => E.Ready (t₁ z)) :=
  (view_Locus E k.owner).and (Def.finite B.H (fun i =>
    (Eval.axis_lt (k.digit i) (Eval.constAxis E.cut)).or
      (Eval.axis_eq (k.digit i) (Eval.constAxis (brim B)))))

theorem view_shiftTime (E : Exchange B) (k : Seen B Γ t₁) :
    Seen B Γ (fun z => E.shiftTime (t₁ z)) :=
  ⟨view_swapAxis E k.owner,k.digit,k.band,k.phase⟩

def Available (E : Exchange B) (m : ℕ) (s : B.O) :=
  ∀ i, listed s i → E.Ready (stamp m s i)

structure Linked (E : Exchange B) (m : ℕ) (s d : B.O) : Prop where
  source : Framed m s
  target : Framed m d
  same : sheet d=sheet s
  ready : Available E m s
  tags : ∀ i, listed s i → stamp m d i=E.shiftTime (stamp m s i)

theorem view_Available (E : Exchange B) (m : ℕ) (l : Object B Γ u) :
    Def B.H Γ (fun z => Available E m (u z)) := by
  unfold Available
  vector_form

theorem view_Linked (E : Exchange B) (m : ℕ) (l : Object B Γ u) (k : Object B Γ v) :
    Def B.H Γ (fun z => Linked E m (u z) (v z)) := by
  have q : Def B.H Γ (fun z => Framed m (u z) ∧ Framed m (v z) ∧ sheet (v z)=sheet (u z) ∧
      Available E m (u z) ∧ ∀ i, listed (u z) i → stamp m (v z) i=E.shiftTime (stamp m (u z) i)) := by
    vector_form
  exact q.congr fun _ => ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun a => ⟨a.source,a.target,a.same,a.ready,a.tags⟩⟩

theorem Available.present (a : Available E m s) (v : Lawful m s) : ∃ d, Linked E m s d := by
  have g : CanStamp (sheet s) (E.shiftTime ∘ stamp m s) :=
    canStamp_of (fun _ _ _ h => view_shiftTime E (view_stamp (object_const _) h _))
  obtain ⟨d,h,p,q⟩ := g.make v.stem
  exact ⟨d,v.framed,h,p,a,q⟩

namespace Linked
variable (h₀ : Linked E m s d)
include h₀

theorem domain : listed d=listed s := by unfold listed;rw [h₀.same]

theorem rev : Linked E.rev m d s := by
  refine ⟨h₀.target,h₀.source,h₀.same.symm,?_,?_⟩
  · intro i t
    rw [h₀.domain] at t
    rw [h₀.tags i t]
    exact (h₀.ready i t).next
  intro i t
  rw [h₀.domain] at t
  rw [h₀.tags i t,(h₀.ready i t).back]

theorem own (t : listed s i) :
    (stamp m d i).owner=E.swapAxis (stamp m s i).owner := by rw [h₀.tags _ t];rfl

theorem paid (t : listed s i) :
    (stamp m d i).digit=(stamp m s i).digit := by rw [h₀.tags _ t];rfl

theorem node (a : Lawful m s) (u : listed d i) : PointOK m d i := by
  rw [h₀.domain] at u
  rw [PointOK,h₀.same,h₀.tags _ u]
  exact ⟨a.tone u,a.begins u,(h₀.ready _ u).allow (a.valid u)⟩

theorem line (a : Lawful m s) (w : edge B.A (sheet d) i j) : LineOK m d i j := by
  rw [h₀.same] at w
  rw [LineOK,h₀.same,h₀.tags _ w.left,h₀.tags _ w.right]
  have p := h₀.ready _ w.left
  have q := h₀.ready _ w.right
  exact ⟨fun g => (p.1.lt q.1).mpr ((a.edge _ _ w).1 g),
    fun g => p.adjacent q ((a.edge _ _ w).2 g)⟩

theorem link (a : Lawful m s) (u : listed d i) (z : hot B.A (sheet d) i) : LinkOK m d i := by
  rw [h₀.domain] at u
  rw [h₀.same] at z
  have t := a.link i u z
  have b := a.route.link i u z
  constructor
  · rw [h₀.same];exact t.cont
  · rw [h₀.same,h₀.own b.source.right,h₀.own u]
    exact ((h₀.ready _ b.source.right).1.lt (h₀.ready _ u).1).mpr t.early
  · rw [h₀.same,h₀.tags _ b.source.left,h₀.tags _ u];exact t.band
  · rw [h₀.same,h₀.tags _ b.source.left,h₀.tags _ u];exact t.slot

  · rw [h₀.same,h₀.paid u,h₀.paid b.source.left];exact t.matchFee
  intro j w
  rw [h₀.same] at w
  have q := (b.dest a.route).1
  rw [h₀.same,h₀.tags _ u,h₀.tags _ q,h₀.tags _ w.right]
  exact ((h₀.ready _ u).bound (h₀.ready _ q) (h₀.ready _ w.right).1
    (a.ray_owner b.stack)).mpr (t.child j w)

theorem lawful (a : Lawful m s) : Lawful m d :=
  ⟨h₀.target,by rw [h₀.same];exact a.live,by rw [h₀.same];exact a.normal,
    fun _ t => h₀.node a t,fun _ _ t => h₀.line a t,fun _ t z => h₀.link a t z⟩

theorem under (a : Lawful m s) (v : E.Locus U.owner) (t : Under U s) :
    Under (E.shiftTime U) d := by
  constructor
  · intro i e
    rw [h₀.domain] at e
    rw [h₀.tags _ e]
    exact ((h₀.ready _ e).lt v).mpr (t.1 _ e)
  rw [h₀.same]
  intro z
  have q := (a.route.link _ a.stem.top z).dest a.route
  rw [h₀.tags _ a.stem.top,h₀.tags _ q.1]
  exact ((h₀.ready _ a.stem.top).bound (h₀.ready _ q.1) v
    (a.ray_owner (a.route.link _ a.stem.top z).stack)).mpr (t.2 z)

end Linked
#print axioms Linked.lawful
#print axioms Linked.under
end
end YNext.Inside.Language.Multi
