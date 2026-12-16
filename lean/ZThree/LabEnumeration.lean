import ZThree.LabSegments

/-! The one unbounded-looking endpoint test in the legality
clauses. Inside a frame it uses a real enumeration in that frame.
At a fixed position it means exactly that the source is below
the critical ordinal. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

open Branch
variable {u w g : Obj D}

def Room (K : Space D) (b x : Obj D) := Admits x ∧
  ((b=top D ∧ mem x (ordinal K)) ∨ (b≠top D ∧ ListedAt x b))

theorem room_top :
    Room K (top D) u ↔ Admits u ∧ mem u (ordinal K) := by
  simp only [Room,ne_eq,not_true_eq_false,false_and,or_false,true_and]

theorem room_actual (p : Admits w) :
    Room K w u ↔ Admits u ∧ ListedAt u w := by
  have e : w≠top D := fun e => nat_zero _ (e ▸ p.2)
  simp only [Room,e,ne_eq,not_false_eq_true,false_and,false_or,true_and]

theorem cert_Room [_root_.Countable M.R] [_root_.Countable M.F] (d : Datum H τ x) :
    Statement H τ (fun _ _ b z => Room K b (x z)) := by
  refine ⟨?_,?_,?_⟩
  · intro _
    let j := Datum.snd H τ
    have q := (j.eq Datum.top).price
    have h := (cert_Admits d.fst).price
    have c : Delta W 1 (extra τ) (fun z => mem (x z.1) (ordinal K)) :=
      d.fst.price (R:=fun _ y => mem y (ordinal K)) ((Plain.mem (Mark.snd _ _)
        (Mark.const H.force.data.first.1)).delta _)
    exact Named.ground (h.and H.rules ((q.and H.rules c).or H.rules
      (q.neg.and H.rules (cert_ListedAt d.fst j).price)))
  · intro v φ A m h z _
    rw [room_actual (h.allowed H.force.data.toWorking),room_top]
    exact and_congr_right fun p => listed_iff H.force.data.toWorking h m p
  intro Γ s e π m
  have o := (cert_Admits d).localAt e _ m
  have k : Engine.Observed Γ (fun _ z => ∃ y, Inside (Γ.site z).stage y ∧
      Surjects (omegaObj D) (lowerSet (x (π z))) y) := by
    refine Engine.Observed.ex ?_
    intro Δ ρ n y t
    exact (cert_Surjects Datum.omega (cert_lowerSet d.fst) (Datum.snd _ _)).localAt
      (e.comp n) _ ((m.comp n).bind t.term)
  refine (o.and k).congr ?_
  intro v z
  have a : Admits (ordinal (s z).stage) :=
    ⟨(limit_iff _).mpr (s z).limit,ordinal_lt.mpr (s z).higher⟩
  rw [room_actual a,e]
  exact and_congr Iff.rfl (exists_congr fun _ =>
    and_congr (before_ordinal _ _).symm Iff.rfl)

def FitsAt (K : Space D) (b a y g : Obj D) :=
  (y=top D ∧ Room K b a) ∨ (y≠top D ∧ Held a y g)

theorem cert_FitsAt [_root_.Countable M.R] [_root_.Countable M.F]
    (p : Datum H τ x) (m : Datum H τ y) (q : Datum H τ z) :
    Statement H τ (fun _ _ b u => FitsAt K b (x u) (y u) (z u)) := by
  unfold FitsAt
  lab_form

#print axioms cert_Room
#print axioms cert_FitsAt
end GapStudy.ThreeSort.Local.Obj.Lab
