import ZThree.PairCare

/-! A large high position, its meeting condition, and a second
complete table at the smaller endpoint. The small table is obtained
by the recursion theorem; no agreement is built into the data.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A S : Space D} {P G a p : Obj D} {φ : Query}

structure Span (W : Scope D) (K A : Space D) (P G : Obj D) (φ : Query) where
  B : Space D
  L : Space D
  t : Obj D
  f : Obj D → Obj D
  j : Obj D → Obj D
  q : Obj D
  r : Obj D
  big : Obj D
  small : Obj D
  fixed : Obj D
  panel : Panel W K A P G φ big fixed
  matchUp : Synchronizes W K A B L P t f q r
  inv : Lift W B t f j
  care : PairCare (level A) t
  smallStored : W.has small
  smallRows : Clock.Table W K P G φ (ordinal B) small

namespace Span

theorem choose (H : Gauge W K P G) (u : W.has (ordinal A))
    (h : High W K (ordinal A)) (φ : Query)
    (w : W.has a) (m : Sub a (level A)) (b : Countable W a) (k : mem p P)
    {J : Obj D → Prop} (d : Demand W (level A) (omegaObj D) J) (ps : List Query) :
    ∃ U : Span W K A P G φ, Sub a U.t ∧ Sub p U.q ∧ J U.t ∧
      ∀ ψ ∈ φ::ps, Decisions W K A P G U.big ψ U.t U.q := by
  obtain ⟨g,z,R⟩ := H.panel u h φ
  have v := Achievable.all_list R.setup (Decisions W K A P G g) (φ::ps)
    (fun ψ _ => R.decisions ψ)
  have y := (d.and R.setup (pair_care_demand R.setup)).toGoal P
  obtain ⟨B,L,t,f,q,r,C,s,v',l,d',c⟩ := H.force.synchronize u h (v.and R.setup y) w m b k
  obtain ⟨j,e⟩ := C.toCondensed.inverse
  obtain ⟨T,p',t'⟩ := Clock.table H φ C.upper (ordinal_ord B)
  exact ⟨⟨B,L,t,f,j,q,r,g,T,z,R,C,e,c,p',t'⟩,s,v',d',l⟩

variable (U : Span W K A P G φ) {x y b : Obj D}

def Below (U : Span W K A P G φ) (b : Obj D) := mem b (ordinal U.B) ∨ b=ordinal U.B

noncomputable def up (U : Span W K A P G φ) (b : Obj D) := by
  classical
  exact if b=ordinal U.B then ordinal A else U.j b

theorem at_top : U.up (ordinal U.B)=ordinal A := by simp [up]

theorem at_old (h : mem b (ordinal U.B)) : U.up b=U.j b := by
  classical
  exact if_neg (fun e => no_self _ (e ▸ h))

include U in
theorem gauge : Gauge W K P G := U.panel.toGauge
include U in
theorem force : Forcing W K P := U.panel.force
theorem top_valid : mem U.r P := U.matchUp.extension.1

theorem limit_lt : counts D < U.B := Height.Lt.trans U.matchUp.highL U.matchUp.ltB
theorem count_here (p : Here x) : Inside U.B x :=
  (inside_ordinal.mpr U.limit_lt).down p

theorem omega_fix (p : Here x) : U.j x=x :=
  U.matchUp.toAlignedHull.includes U.inv U.force.data.first.1
    ((inside_ordinal.mpr U.matchUp.highL).down p)

theorem count_named (p : Here x) : mem x U.t := by
  have u := U.inv.into _ (U.count_here p)
  rwa [U.omega_fix p] at u

theorem in_nat (u : Inside U.B x) : Here (U.j x) ↔ Here x := by
  constructor
  · intro p
    have m := U.count_here p
    exact (U.inv.inject u m).mp (U.omega_fix p).symm |>.symm ▸ p
  intro p
  rwa [U.omega_fix p]

theorem in_set (v : Sub a (omegaObj D)) (u : Inside U.B x) :
    mem (U.j x) a ↔ mem x a := by
  constructor
  · intro m
    have h := (U.in_nat u).mp (v _ m)
    rwa [U.omega_fix h] at m
  intro m
  rwa [U.omega_fix (v _ m)]

theorem upper_lt (h : U.Below b) :
    mem (U.up b) (ordinal A) ∨ U.up b=ordinal A := by
  rcases h with h|rfl
  · have e := (mem_ordinal _ _).mp h
    rw [U.at_old h]
    exact .inl ((mem_ordinal _ _).mpr
      ⟨U.inv.large U.matchUp.toCondensed e.1,(U.inv.ord_iff U.matchUp.toCondensed e.1).mpr e.2⟩)
  exact .inr U.at_top

theorem upper_named (h : U.Below b) : mem (U.up b) U.t ∨ U.up b=ordinal A := by
  rcases h with h|rfl
  · rw [U.at_old h]
    exact .inl (U.inv.into _ ((mem_ordinal _ _).mp h).1)
  exact .inr U.at_top

theorem ord (h : U.Below b) : Ordinal b :=
  h.elim (member_ord (ordinal_ord _)) (fun e => e.symm ▸ ordinal_ord _)

theorem up_ord (h : U.Below b) : Ordinal (U.up b) :=
  (U.upper_lt h).elim (member_ord (ordinal_ord _)) (fun e => e.symm ▸ ordinal_ord _)

end Span
#print axioms Span.choose
end GapStudy.ThreeSort.Local.Obj
