import YNext.LimitedVertical

/-! By the lifting theorem, a large-end answer can be brought back
with the entire specified prefix. Only the lifted cut price has to
fit the horizon. -/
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



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

variable {b : Fin (m+1)}

variable {H : Moment B (m+1)}


namespace CapGame
variable (a₀ : CapGame T R H) (x : Locked T R δ)
include a₀ x

theorem lower (w : Clear T R d) (h : Under H d) (y : Low δ d) :
    ∃ s, Linked (rise δ) m s d ∧ Clear T R s := by
  obtain ⟨s,q⟩ := low_present x.rich.toCore w.1 y
  have p : (rise δ).shiftTime (roof m δ.val)=roof m (brim B) := by
    apply Moment.equal
    · exact (rise δ).move
    · rfl
    · exact ((rise_ready (U:=roof m δ.val) (δ:=δ)).mpr le_rfl).digit.trans (rise δ).move
    rfl
  have t := a₀.vertical x (roof m δ.val) le_rfl _ _ q
  have v : R (roof m (brim B)) d :=
    (a₀.read _ _).mpr ⟨w.1.ceiling (Canonical.le_height B.H _),w,h⟩
  rw [p] at t
  exact ⟨s,q,a₀.clear (t.mp v).1⟩

theorem reflect (a : Lawful m s) (c : listed s (P B.A k))
    (u : (stamp m s (P B.A k)).owner≤δ.val)
    (p : R ((rise δ).shiftTime (stamp m s (P B.A k))) d) (w : Fixed δ m s k d)
    (on_image : ∀ i, listed s i → i<P B.A k → listed d (φ B.A k i)) :
    ∃ g, sheet g=sheet d ∧ Keeps m s k g ∧ R (stamp m s (P B.A k)) g := by
  have b : ∀ i, listed s i → i<P B.A k → (stamp m s i).owner≤δ.val :=
    fun _ h l => (Moment.owner_le (a.strict h c l).le).trans u
  obtain ⟨z,q⟩ := required s k δ m
  have l := ClosedRead.plate_low x.rich.toCore (sheet d)
    ((ClosedRead.label x.rich.toCore _).mpr (rise_ready.mpr u).next)
  have y := ClosedRead.plate_low x.rich.toCore k (q.low x.rich b)
  obtain ⟨f,h,e⟩ := x.restore _ _ l y ⟨d,q.preserve.mpr ⟨p,rfl,w⟩⟩
  obtain ⟨t,n,j⟩ := q.preserve.mp e
  obtain ⟨g,m₀⟩ := low_present x.rich.toCore (a₀.fits t).1 h
  have r := ((a₀.vertical x _ u _ _ m₀).mp t).1
  refine ⟨g,m₀.same.symm.trans n,?_,r⟩
  intro i v t'
  have e₀ := j i v t'
  have d₀ : listed g (φ B.A k i) := by
    rw [←m₀.domain,listed,n]
    exact on_image i v t'
  rw [m₀.tags _ d₀] at e₀
  exact ((m₀.ready _ d₀).back.symm.trans (congrArg _ e₀)).trans (rise_ready.mpr (b i v t')).back

theorem supply (a : Lawful m s) (c : Gate B.A k (sheet s))
    (v : Supply B.A k (sheet s) (sheet d)) (u : (stamp m s (P B.A k)).owner≤δ.val)
    (p : R ((rise δ).shiftTime (stamp m s (P B.A k))) d) (w : Fixed δ m s k d) :
    ∃ g, sheet g=sheet d ∧ Call R s k g := by
  obtain ⟨g,e,h,r⟩ := a₀.reflect x a c.cut u p w (fun _ m l => (v.low.point _ m l).marked)
  exact ⟨g,e,⟨c,by rw [e];exact v,h⟩,r⟩



theorem restore (a : Lawful m s)
    (c : Gate B.A k (sheet s)) (v : Supply B.A k (sheet s) (sheet d))
    (u : (stamp m s (P B.A k)).owner≤δ.val) (t : Clear T R d) (w : Fixed δ m s k d)
    (l : placeAt δ m s (P B.A k)≤H) :
    ∃ g, sheet g=sheet d ∧ Call R s k g :=
  a₀.supply x a c v u (a₀.apply_at t (w.bound a t.1 c v u) l) w

end CapGame
#print axioms CapGame.lower
#print axioms CapGame.restore
end
end YNext.Inside.Language
