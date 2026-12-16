import YNext.LimitedBand

/-! The only price needed to eliminate a single paired row is the
lifted price at its pivot. It is unchanged under a cold update. -/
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


theorem Aligned.work_under (x : Aligned δ m s r) (z : CapGame T R H) (l : Locked T R δ)
    (a : Clear T R s) (b : placeAt δ m s (pivot B.A r)≤H) :
    T.good (pile B.A (sheet s) r) :=
  a.bounded_duet z l (x.work.usable a.1.route) (x.pairing a.1) b

theorem Joins.good_under (v : Joins δ m s r d) (x : Aligned δ m s r)
    (a : Clear T R s) (z : CapGame T R H) (l : Locked T R δ)
    (b : placeAt δ m s (pivot B.A r)≤H) : Good T d := by
  rw [Good,v.1,(x.work.writes a.1.live).stamp.rows]
  exact x.work_under z l a b

theorem Cap.cold_under (h : Cap δ m s r) (a : Clear T R s) (z₀ : CapGame T R H)
    (l₀ : Locked T R δ) (e : slot B.A (sheet s) (center B.A r)≠0) (b : Joins δ m s r d)
    (g₀ : placeAt δ m s (pivot B.A r)≤H) :
    Clear T R d := by
  let X := fun d => ∃ s r, Clear T R s ∧ Cap δ m s r ∧ Joins δ m s r d ∧
    slot B.A (sheet s) (center B.A r)≠0 ∧ placeAt δ m s (pivot B.A r)≤H
  have f₀ : Internal X := by
    apply z₀.internal
    intro Y Γ u p q
    unfold X
    game_form
  refine clear_of f₀ ⟨s,r,a,h,b,e,g₀⟩ b.2.legal ?_ ?_
  · rintro d ⟨s,r,a,h,v,_,g₀⟩
    exact v.good_under h.1 a z₀ l₀ g₀
  rintro d ⟨s,r,a,h,v,e,g₀⟩ k g c
  obtain ⟨f,t⟩ := v.2.limited_receive a z₀ c
  have gate := c.1.1
  have u := c.1.2.1
  rw [v.1] at gate u
  have q := h.1.work.receive e gate t.receipt (t.blue a.1)
  have y : Cap δ m f (baseRow B.A k (sheet s)) := by
    refine ⟨h.1.scan a.1 t q,?_⟩
    rw [q.cold_center e,(q.got.icon q.work.central.right).start]
    exact h.2
  obtain ⟨l,p⟩ := y.install t.result.1
  have m₀ := p.2
  rw [Aligned.fixed_pay t q] at m₀
  refine ⟨l,t.silent v.2 m₀ (by rw [v.1];exact (h.1.work.silent a.1.live e).idle) ?_,
    f,_,t.result,y,p,q.stable e,(Aligned.fixed_pay t q).trans_le g₀⟩
  rw [v.1,p.1]
  exact q.silent_step e gate u t.low



variable {x : B.N}
theorem limited_traverse (a : Clear T R s) (z : CapGame T R H) (p : Flight B.A (sheet s) x k)
    (v : Aligned δ m s (laterRow B.A (sheet s) x 0))
    (step : ∀ i, i<k → ∀ d, ChainMarks δ m s x i d → Clear T R d →
      Cap δ m d (laterRow B.A (sheet s) x i) →
      ∃ f, Joins δ m d (laterRow B.A (sheet s) x i) f ∧ Clear T R f) :
    ∃ f, ChainMarks δ m s x k f ∧ Clear T R f ∧ Aligned δ m f (laterRow B.A (sheet s) x k) := by
  let P := fun i => ∃ d, ChainMarks δ m s x i d ∧ Clear T R d ∧
    Aligned δ m d (laterRow B.A (sheet s) x i)
  have t : Numeric (fun i => i≤k → P i) := by
    apply z.numeric
    intro Y Γ u h e
    unfold P
    game_form
  have y : ∀ i, i≤k → P i := by
    apply Case.walk _ t
    · exact fun _ => ⟨s,chain_zero_marks ..,a,v⟩
    intro i ih
    rw [←add_one]
    intro e
    have l := succ_le.mp e
    obtain ⟨d,b,c,g⟩ := ih l.le
    obtain ⟨f,h,u⟩ := step _ l _ b c (b.cap p l g)
    exact ⟨f,b.next p c.1 l.le h,u,b.later p c.1 l g h⟩
  exact y k le_rfl



#print axioms Cap.cold_under
#print axioms limited_traverse
end
end YNext.Inside.Language
