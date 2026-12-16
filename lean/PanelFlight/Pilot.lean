import PanelRow.AllRed

namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ R S V : (digits D t).N}

variable {ψ : Query} {δ β γ : Obj D}


/-! A guide for a row whose pivot is still strictly below the
right endpoint of one master graph. The first member uses this
same representation as every subsequent member. -/
structure Pilot (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D) (θ ψ : Query)
    (d : Obj D) (R : M.N) (c γ β h : Obj D) : Prop where
  color : RowLabel t d R c (Branch.trim (pos d (pivot (digits D t) R)) h)
  map : At h (pos d (pivot (digits D t) R)) c
  route : Branch.Reach v G θ ψ (pos d (minPt (digits D t) R)) (pos d (pivot (digits D t) R))
    γ β h
  pay : Cert v G θ c (exitSlot t d R) d

noncomputable abbrev centerSlot (t : History.TrueArithmetic M) (d : Obj D) (R : M.N) :=
  natObj D (Arith.Moves.slot (digits D t) (sheet d) (center (digits D t) R))

namespace Pilot
variable (a0 : Pilot t v G θ ψ d R c γ β h)
local notation "I" => pivot A R
local notation "Y" => center A R
local notation "U" => pos d I
local notation "Z" => pos d Y
local notation "MN" => pos d (minPt A R)
local notation "L" => Branch.trim Z h
include a0

theorem bound : before c β := a0.route.root.retained.bound a0.map
theorem flow (p : Paint t v d) : Usable t v G θ ψ d R c (Branch.trim U h) :=
  ⟨a0.color,(a0.route.steps a0.map (.inl rfl) (p.selected _ a0.color.numeric.cut)).2 _
    (nat_mem _ _)⟩

theorem whole (e : Z=γ) (a : Liftable A (sheet d) R) (r : Arith.Moves.slot A (sheet d) Y=0) :
    RedLift t v G θ ψ d R c β h :=
  ⟨a,r,a0.color,a0.map,e.symm ▸ a0.route⟩

theorem raised (p : Paint t v d) : U=Z ∨ before U Z :=
  (p.edge_rank a0.color.numeric.central).elim Or.inr (fun b => .inl b.1)

theorem row (p : Paint t v d) (m : At h Z i) :
    Branch.Reach v G θ ψ MN Z γ β h ∧ Guide v G θ ψ MN Z i L (centerSlot t d R) := by
  have a := a0.raised p
  refine ⟨?_,(a0.route.steps m a (p.selected _ a0.color.numeric.central.right)).2 _ (nat_mem _ _)⟩
  exact a.elim (fun r => r ▸ a0.route) a0.route.next

theorem fire (p : Paint t v d) (m : At h Z i) (a : Liftable A (sheet d) R)
    (r : Arith.Moves.slot A (sheet d) Y=0) : RedLift t v G θ ψ d R c i L := by
  have k := a0.color.numeric.central
  have f := (p.sorted _ _ k).1 r
  refine ⟨a,r,?_,at_trim.mpr ⟨f,a0.map⟩,
    a0.route.cut m (.inr f) (p.selected _ k.right)⟩
  erw [trim_twice f];exact a0.color

variable [_root_.Countable M.R] [_root_.Countable M.F]

omit a0 in
theorem move {q : ℕ} (E : Arena W K q) {H : Gauge W K P E.G} [Reports H ψ]
    (a1 : Pilot t v E.G θ ψ d R c γ β h)
    (p : Plays t H v θ) (b : Answers t v E.G θ ψ) (w : W.has β)
    (a : Liftable A (sheet d) R) (l : before Z γ) (sm : Smaller t v E.G θ ψ β) :
    ∃ i s, At h Z i ∧ Cert v E.G θ i (centerSlot t d R) s ∧ Insert t d R c L s := by
  have wc := Scope.lower w a1.bound
  have v0 := a1.pay.paint p wc
  obtain ⟨i,m⟩ := a1.route.root.base.all _ l
  have y := a1.route.root.retained.bound m
  have k : Workspace v i := ⟨Scope.lower w y,(a1.row v0 m).2.right⟩
  by_cases o : Arith.Moves.slot A (sheet d) Y=0
  · obtain ⟨s,e,f⟩ := (sm i y k).permit p k.present (a1.fire v0 m a o) a1.pay
    exact ⟨i,s,m,by unfold centerSlot;erw [o];exact e,f⟩
  have z := a1.color.numeric.central
  have u := (v0.sorted _ _ z).2 o
  have r := a1.route.root.base.unique a1.map (show At h U i by erw [u];exact m)
  have y0 := (v0.edge_rank z).resolve_left (fun f => Obj.irrefl _ (u ▸ f))
  obtain ⟨s,l,quiet,u⟩ := (a1.flow v0).stable E p b wc a1.pay rfl o k
    (show Here (centerSlot t d R) from nat_mem _ _) (.inr ⟨r,y0.2⟩)
  exact ⟨i,s,m,l,quiet.insert _ u⟩

#print axioms move
end Pilot

end GapStudy.ThreeSort.Local.Obj.Lab
