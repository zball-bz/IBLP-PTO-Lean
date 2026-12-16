import ZThree.SlotTower

/-! Successful requests at a high position are captured by one
ground pair of parameters. The pair consists of the parameter of
the request and a forcing condition. The chosen witness then
works in the same generic reading. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space Clock Terms
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A B : Space D} {P G x d p : Obj D} {φ ψ : Query} {H : Gauge W K P G}
    {C : Spec H} {v : Generic W K P} {n r : ℕ} {R : Cell D}

def Pickup (Y : RequestName C φ (tag D n)) (R : Cell D) (x p d : Obj D) :=
  R d p ∧ Y.value (x,d) p

theorem pickup_requirement (w : Prepared W (r+1) K) (h : Price W (max 1 n) R)
    (l : n≤r+1) (Y : RequestName C φ (tag D n)) :
    Require W K (r+1) (Captures W (extra (OneArg D)) (fun z => Pickup Y R z.1 z.2)) := by
  refine (Packs.one D).up.existential w ?_
  have x := (Mark.id W).fst.fst
  have p := (Mark.snd W (OneArg D)).fst
  have d := Mark.snd W (extra (OneArg D))
  exact (w.schemas.rules _ le_rfl).both ((h.read d p).weaken (by omega))
    ((Y.double x d p false).weaken (by omega))

theorem pickup_iff (t : Engine.Tests G ψ C.request) (Y : RequestName C φ (tag D n))
    (m : MatchesAt H φ n R (level A)) (u : W.has (ordinal A)) (a : High W K (ordinal A))
    (e : Inside A x) :
    v.verifies G φ ψ (ordinal A) (tag D n) x d ↔
      Inside A d ∧ ∃ p, v.has p ∧ Pickup Y R x p d := by
  have j := tag_mem D n
  have k (b : Inside A d) :
      v.verifies G φ ψ (ordinal A) (tag D n) x d ↔
        ∃ p, v.has p ∧ Pickup Y R x p d := by
    have h := (WithinSet.one ((mem_level _ _).mpr e)).bind ((mem_level _ _).mpr b)
    rw [t v φ u (v.pos_fixed (.inr a)) j ((before_ordinal _ _).mpr e)
      ((before_ordinal _ _).mpr b),←Y.read u (.inr a) _ h v]
    have z := Y.regular _ (h.active (Scope.lower_level u))
    refine (v.conj (gamma_regular H φ u _ _).keep z.keep).symm.trans ?_
    exact exists_congr fun _ => and_congr_right fun r => and_congr
      (m A rfl u a d ((before_ordinal _ _).mpr b) _ (v.legal r)).symm Iff.rfl
  exact ⟨fun h => ⟨h.chosen.inside,(k h.chosen.inside).mp h⟩,fun ⟨b,h⟩ => (k b).mpr h⟩

theorem reflects (t : Engine.Tests G ψ C.request)
    (Y : RequestName C φ (tag D n)) (s : MatchesAt H φ n R (level A))
    (m : MatchesAt H φ n R (level B)) (u : W.has (ordinal A)) (a : High W K (ordinal A))
    (w : W.has (ordinal B)) (b : High W K (ordinal B)) (l : A ≤ B)
    (e : Captures W (extra (OneArg D)) (fun z => Pickup Y R z.1 z.2) (level A)) :
    v.mirror G φ ψ A B id (tag D n) := by
  rintro x h ⟨d,k⟩
  obtain ⟨z,p,j,q⟩ := (pickup_iff t Y m w b (h.up l)).mp k
  have y := (H.force.inside (v.legal j)).up ((high_iff u).mp a).2.1.1
  have h' := (WithinSet.one ((mem_level _ _).mpr h)).bind ((mem_level _ _).mpr y)
  have d' := Scope.down (Scope.lower_level w) ((mem_level _ _).mpr z)
  obtain ⟨r,g,f⟩ := e (x,p) h' ⟨d,d',q⟩
  exact ⟨r,(pickup_iff t Y s u a h).mpr ⟨(mem_level _ _).mp g,p,j,f⟩⟩

#print axioms pickup_requirement
#print axioms reflects
end GapStudy.ThreeSort.Local.Obj.Lab
