import YNext.LimitedCold

/-! A growing reply fits whenever its terminal centre does.
The old members use only strictly earlier times on the same
axis. The new terminal member pays exactly the original time. -/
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


theorem Warm.bounded_test (z₀ : CapGame T R H) (δ : Hull.Gate B) (U : Moment B (m+1)) :
    Internal (Warm T R δ U) := by
  apply z₀.internal
  intro Y Γ u p h
  unfold Warm
  game_form



theorem Warm.good_under (z : CapGame T R H) (x : Locked T R δ) (l : U≤H)
    (v : Warm T R δ U d) : Good T d := by
  obtain ⟨_,_,a,b,h,_,p⟩ := v
  exact h.good_under b.1 a z x ((b.1.center_lt a.1 b.2).le.trans (p.trans_le l))

theorem Cap.earlier_under (a : Clear T R s) (z₀ : CapGame T R H) (l₀ : Locked T R δ)
    (ih : ∀ V, V<U → Heating T R δ V) (v : Cap δ m s r)
    (bound : U≤H) (p : placeAt δ m s (center B.A r)<U) :
    ∃ d, Joins δ m s r d ∧ Clear T R d := by
  obtain ⟨d,b⟩ := v.install a.1
  refine ⟨d,b,?_⟩
  by_cases h : slot B.A (sheet s) (center B.A r)=0
  · exact ih _ p s r d a v b h rfl
  exact v.cold_under a z₀ l₀ h b (((v.1.center_lt a.1 v.2).trans p).le.trans bound)



namespace Native
variable (n₀ : Native T R δ s r k g f)
local notation "N" => countNew B.A k (sheet s)
local notation "Y₀" => familyTable B.A k (sheet s)
local notation "L" => laterRow B.A (sheet f) Y₀
local notation "V₀" => result B.A k (sheet s) (sheet f)
local notation "W₀" => placeAt δ m s (center B.A r)
include n₀

theorem limited_prior (z : CapGame T R H) (q : Locked T R δ) (bound : W₀≤H) (ih : ∀ V, V<W₀ → Heating T R δ V) :
    ∃ d, ChainMarks δ m f Y₀ N d ∧ Clear T R d ∧ Aligned δ m d (L N) := by
  have sc := n₀.grown.scan
  have w := n₀.cap.1.scan n₀.lawful n₀.got sc
  apply limited_traverse n₀.got.result z n₀.grown.build (by rw [sc.actual];exact w)
  intro i l d e t h
  exact h.earlier_under t z q ih bound (n₀.before e l)

theorem limited_last (z : CapGame T R H) (q : Locked T R δ) (bound : W₀≤H) (ih : ∀ V, V<W₀ → Heating T R δ V) :
    ∃ d, Warm T R δ W₀ d ∧ ChainMarks δ m f Y₀ (N+1) d := by
  obtain ⟨h,w,a,b⟩ := n₀.limited_prior z q bound ih
  have g := n₀.grown
  have p := g.scan
  have v : Cap δ m h (L N) := ⟨b,by rw [w.sheet_eq,p.actual];exact g.terminal.1.cont⟩
  obtain ⟨d,u⟩ := v.install a.1
  have e : slot B.A (sheet h) (center B.A (L N))=0 := by
    rw [w.sheet_eq,p.actual];exact g.terminal.2.1
  exact ⟨d,⟨h,_,a,v,u,e,n₀.terminal w⟩,w.next g.build a.1 le_rfl u⟩


end Native

theorem Warm.step_under (z : CapGame T R H) (x : Locked T R δ)
    (bound : U≤H) (ih : ∀ V, V<U → Heating T R δ V)
    (w : Warm T R δ U d) (c : Call R d k g) :
    ∃ l, Use m d k g l ∧ Warm T R δ U l := by
  obtain ⟨s,r,a,h,p,b,u⟩ := w
  obtain ⟨f,t⟩ := p.2.limited_receive a z c
  have y : Growth B.A (sheet s) r k (sheet f) :=
    (h.1.lift a.1 h.2).receive b (by rw [←p.1];exact c.1.1) t.receipt (t.blue a.1)
  have n₀ : Native T R δ s r k g f := ⟨a.1,h,t,y⟩
  subst U
  obtain ⟨l,e,m₀⟩ := n₀.limited_last z x bound ih
  exact ⟨l,n₀.answer p m₀ e.lawful c.1,e⟩



theorem CapGame.heating (z : CapGame T R H) (x : Locked T R δ)
    (U : Moment B (m+1)) : U≤H → Heating T R δ U := by
  refine z.earlier (P:=fun W => W≤H → Heating T R δ W)
    (fun _ v h => (leTime v (Seen.fixed _)).imp (view_Heating T h δ v)) ?_ U
  intro W ih b s r d a u l e t
  have k := fun V (q : V<W) => ih V q (q.le.trans b)
  exact clear_of (Warm.bounded_test z δ W) ⟨_,_,a,u,l,e,t⟩ l.2.legal
    (fun _ => Warm.good_under z x b) (fun _ w _ _ c => Warm.step_under z x b k w c)

theorem Cap.append_under (q : Cap δ m s r) (z : CapGame T R H) (x : Locked T R δ)
    (a : Clear T R s) (b : placeAt δ m s (center B.A r)≤H) :
    ∃ d, Joins δ m s r d ∧ Clear T R d := by
  obtain ⟨d,p⟩ := q.install a.1
  refine ⟨d,p,?_⟩
  by_cases u : slot B.A (sheet s) (center B.A r)=0
  · exact z.heating x _ b _ _ _ a q p u rfl
  exact q.cold_under a z x u p ((q.1.center_lt a.1 q.2).le.trans b)

#print axioms CapGame.heating
#print axioms Cap.append_under
end
end YNext.Inside.Language
