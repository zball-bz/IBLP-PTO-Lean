import PanelFlight.Complete
import ZThree.SeatEntry
import ZThree.SeatDefense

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

variable [_root_.Countable M.R] [_root_.Countable M.F]


variable {B : Space D}

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Climb.pilot (u : Climb t v G θ ψ c d s i₀ j₀ δ γ g)
    (a : ASeat A (sheet d) i₀ j₀ n x₀) (q : Cert v G θ (ordinal K) (Terms.tag D 1) s)
    (h : Paint t v s) :
    Pilot t v G θ ψ s (laterRow A (sheet s) x₀ 0) (ordinal K) γ c g := by
  have e : Stair A (sheet s) i₀ j₀ n x₀ := by erw [u.code];exact a.reading.shifted
  obtain ⟨v0,w⟩ := u.operated a h
  refine ⟨?_,?_,?_,by erw [w];exact q⟩
  · erw [e.beginAt.piv,u.first];exact v0.1
  · erw [e.beginAt.piv,u.first];exact u.critical
  erw [e.beginAt.left,e.beginAt.piv,u.base,u.first];exact u.reach

theorem tower_solved {j : ℕ} (E : Arena W K j) {H : Gauge W K P E.G} [Reports H ψ]
    (p : Plays E.truth H v θ) (z : Answers E.truth v E.G θ ψ)
    (u : v.Enough E.G θ [ψ]) (wc : W.has (ordinal B)) (b : High W K (ordinal B)) :
    SeatSolved E.truth v E.G θ .tower (ordinal K) (ordinal B) := by
  intro d a i n x q e t0 w
  let t := E.truth
  change ASeat (digits D t) (sheet d) a i n x at e
  obtain ⟨δ,γ,g,s,k,h⟩ := climb p u wc b q e t0 w
  have m := h.pilot e k (k.paint p H.force.data.first.1)
  apply flight_complete E p z wc (h.flight e) m (fun _ l => h.short e l)
  have r : Stair (digits D t) (sheet s) a i n x := by erw [h.code];exact e.reading.shifted
  erw [r.length,nxt,add_comm n (1 : (digits D t).N),add_assoc]

#print axioms tower_solved

end GapStudy.ThreeSort.Local.Obj.Lab
