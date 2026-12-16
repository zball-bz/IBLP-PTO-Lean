import YNext.GameHeating

/-! Growth and closure of an arbitrary checked family. The induction
on the centre is internal, with no external well ordering hypothesis
on the input model. -/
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


theorem Warm.lawful (x : Warm T R δ U d) : Lawful m d := by
  obtain ⟨_,_,_,_,p,_,_⟩ := x
  exact p.2.legal

theorem Warm.step (z : Game T R) (x : Locked T R δ)
    (ih : ∀ V, V<U → Heating T R δ V)
    (w : Warm T R δ U d) (c : Call R d k g) :
    ∃ l, Use m d k g l ∧ Warm T R δ U l := by
  obtain ⟨s,r,a,h,p,b,u⟩ := w
  obtain ⟨f,t⟩ := p.2.receive a z c
  have y : Growth B.A (sheet s) r k (sheet f) :=
    (h.1.lift a.1 h.2).receive b (by rw [←p.1];exact c.1.1) t.receipt (t.blue a.1)
  have n₀ : Native T R δ s r k g f := ⟨a.1,h,t,y⟩
  subst U
  obtain ⟨l,e,m₀⟩ := n₀.last z x ih
  exact ⟨l,n₀.answer p m₀ e.lawful c.1,e⟩

theorem Locked.heating (x : Locked T R δ) (z : Game T R) (U : Moment B (m+1)) :
    Heating T R δ U := by
  refine z.earlier (P:=Heating T R δ) (fun _ v h => view_Heating T h δ v) ?_ U
  intro W ih s r d a u l e t
  exact clear_of (Warm.internal z δ W) ⟨_,_,a,u,l,e,t⟩ l.2.legal (fun _ => Warm.good z x)
    (fun _ w _ _ c => Warm.step z x ih w c)

theorem Cap.clear (q : Cap δ m s r) (z : Game T R) (x : Locked T R δ)
    (a : Clear T R s) (p : Joins δ m s r d) : Clear T R d := by
  by_cases u : slot B.A (sheet s) (center B.A r)=0
  · exact x.heating z _ _ _ _ a q p u rfl
  exact q.cold a z x u p

theorem Cap.append (q : Cap δ m s r) (z : Game T R) (x : Locked T R δ)
    (a : Clear T R s) : ∃ d, Joins δ m s r d ∧ Clear T R d := by
  obtain ⟨d,p⟩ := q.install a.1
  exact ⟨d,p,q.clear z x a p⟩

theorem flight_good (z : Game T R) (x : Locked T R δ) (a : Clear T R s)
    (p : Flight B.A (sheet s) i k)
    (v : Aligned δ m s (laterRow B.A (sheet s) i 0))
    (h : Arith.size B.A (raw B.A (sheet s))+(k+1)=Arith.size B.A i) : T.good i := by
  obtain ⟨d,t,g,u⟩ := traverse a z p v (fun _ _ _ _ b c => c.append z x b)
  have h₀ := u.good z x g
  rw [t.sheet_eq,←chain_line a.1.live.2.2.canonical,scene_closed p.scene h] at h₀
  exact h₀

#print axioms Locked.heating
#print axioms Cap.append
#print axioms flight_good
end
end YNext.Inside.Language
