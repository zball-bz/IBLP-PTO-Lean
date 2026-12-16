import YNext.LimitedHeat

/-! Opening a stair at a bounded last band. Every pivot of the
opened flight is an old point below the former tip, so its lifted
mark is exactly an original mark under the same deadline. -/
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


theorem CapGame.flight (z : CapGame T R H) (x : Locked T R δ) (a : Clear T R s)
    (p : Flight B.A (sheet s) i k)
    (v : Aligned δ m s (laterRow B.A (sheet s) i 0))
    (h : Arith.size B.A (raw B.A (sheet s))+(k+1)=Arith.size B.A i)
    (b₀ : ∀ j, j≤k → placeAt δ m s (pivot B.A (laterRow B.A (sheet s) i j))≤H) :
    T.good i := by
  obtain ⟨d,t,g,u⟩ := limited_traverse a z p v (by
    intro j l d w b c
    apply c.append_under z x b
    have e := b₀ _ (succ_le.mpr l)
    rw [(p.step _ l).pivot_eq] at e
    rw [placeAt,w.carry _ (p.edges _ l.le).right]
    exact e)
  have y : placeAt δ m d (pivot B.A (laterRow B.A (sheet s) i k))≤H := by
    rw [placeAt,t.carry _ (p.edges _ le_rfl).left]
    exact b₀ _ le_rfl
  have h₀ := u.work_under z x g y
  rw [t.sheet_eq,←chain_line a.1.live.2.2.canonical,scene_closed p.scene h] at h₀
  exact h₀

theorem Clear.stair_under (a : Clear T R s) (z : CapGame T R H) (b : ASeat B.A (sheet s) i j k r)
    (t : (stamp m s (tip B.A (sheet s))).owner=brim B) (within : Under H s) : T.good r := by
  obtain ⟨δ,q,w⟩ := z.lock s
  obtain ⟨d,u,v⟩ := z.lower w a within q
  have l := (a.1.owner_on b.stair.firstEdge.left a.1.stem.top
    (a.1.stem.max _ b.stair.firstEdge.left) b.cont).trans t
  have e := u.lower_top b.stair.firstEdge.left l
  have y := u.lower_top a.1.stem.top t
  rw [u.same] at y b
  obtain ⟨f,p,c,h,g⟩ := v.reset_under z v.1.stem.top (crown_origin B m)
    (by rw [y];exact δ.property.2) (pos_one B.A).ne'
  have p₀ : sheet f=promoted B.A (sheet d) 1 := p
  have x := read_stair b v.1 e c p₀ h
  refine z.flight w g (k:=k) (by rw [p₀];exact b.flight) x ?_ ?_
  · rw [c.prune.raw,b.stair.length,nxt,add_comm k 1,add_assoc]
  intro j t
  have r₀ := b.stair.before v.1.stem t
  have r₁ := (b.stair.central j t).left
  have r₂ : tip B.A (sheet f)=tip B.A (sheet d) := by rw [p₀,b.reading.facts.tip]
  have r₃ := c.keep _ (c.prune.inside r₁ (r₀.le.trans_eq r₂.symm)) (r₀.trans_eq r₂.symm)
  rw [p₀,b.reading.line_eq,placeAt,r₃,←u.tags _ r₁]
  exact (within.1 _ (by rw [u.domain];exact r₁)).le

#print axioms CapGame.flight
#print axioms Clear.stair_under
end
end YNext.Inside.Language
