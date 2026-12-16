import ZThree.SlotStep

/-! If an ambient failed trace exists, the capture requirement
places one in the current high stage. The current slot can then be
recovered from the actual cells already matched there. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space Clock Terms
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G b d p : Obj D} {φ : Query} {H : Gauge W K P G} {C : Spec H}
    {n r : ℕ} {F : Matrix D} {R : Cell D}

def MatchesAt (_H : Gauge W K P G) (φ : Query) (n : ℕ) (R : Cell D) (t : Obj D) :=
  ∀ S, level S=t → W.has (ordinal S) → High W K (ordinal S) →
    ∀ d, before d (ordinal S) → ∀ p, mem p P →
      (R d p ↔ Gamma W K P G φ (ordinal S) (tag D n) d p)

def Synchronized (H : Gauge W K P G) (φ : Query) (n : ℕ) (F : Matrix D) (t : Obj D) :=
  ∀ j, j<n → MatchesAt H φ j (F j) t

def CounterIn (B : ErrorName C φ (tag D n)) (F : Matrix D) :=
  Captures W (extra (OneArg D)) (fun z t => Reject B F z.1 z.2 t)

theorem counter_iff (B : ErrorName C φ (tag D n))
    (s : Synchronized H φ n F (level A)) (k : CounterIn B F (level A))
    (u : W.has (ordinal A)) (e : High W K (ordinal A)) (a : before d (ordinal A))
    (m : mem p P) :
    (∃ t, W.has t ∧ Reject B F d p t) ↔
      ∃ q, mem q P ∧ Sub p q ∧ Bad B (ordinal A) d q := by
  have j := (high_iff u).mp e
  have t : WithinSet (level A) (extra (OneArg D)) (d,p) :=
    (WithinSet.one ((level_order _ _).mpr a)).bind
      ((mem_level _ _).mpr ((H.force.inside m).up j.2.1.1))
  have r (q) (z : mem q P) := fun i (l : i<n) x (h : before x (ordinal A)) =>
    s i l A rfl u e _ h q z
  constructor
  · intro b
    obtain ⟨t,y,l,q,v,w,h,g⟩ := k (d,p) t b
    have z := (level_order _ _).mp y
    exact ⟨q,v,w,t,z,h,(pays_iff z (r q v)).mp ⟨l,g⟩⟩
  rintro ⟨q,v,w,t,z,h,g⟩
  obtain ⟨l,c⟩ := (pays_iff z (r q v)).mpr g
  exact ⟨t,Scope.lower u z,l,q,v,w,h,c⟩

theorem matches_next [_root_.Countable M.R] [_root_.Countable M.F]
    (e : Engine.Implements G φ C.row)
    (L : GateName C φ (tag D n)) (B : ErrorName C φ (tag D n))
    {t : Obj D} (s : Synchronized H φ n F t) (k : CounterIn B F t) :
    MatchesAt H φ n (NextCell L B F) t := by
  intro A r u j d v p h
  subst t
  rw [high_row e L B u (.inr j) v (tag_mem _ _) h]
  exact and_congr Iff.rfl (not_congr (counter_iff B s k u j v h))

theorem lower_schemas (s : Schemas W r) (l : n≤r) : Schemas W n :=
  ⟨fun _ h => s.rules _ (h.trans l),fun _ h => s.collect _ (h.trans_le l),
    fun _ h => s.sigma _ (h.trans_le l)⟩

theorem gets_counter (w : Prepared W (r+1) K) (B : ErrorName C φ (tag D (n+2)))
    (k : Budget W F (n+2)) (h : n+1≤r+1) :
    Require W K (r+1) (CounterIn B F) := by
  refine (Packs.one D).up.existential w ?_
  exact (reject_cost B k (lower_schemas w.schemas h) (Mark.id _).fst.fst
    (Mark.snd _ _).fst (Mark.snd _ _)).weaken h

#print axioms counter_iff
#print axioms matches_next
#print axioms gets_counter
end GapStudy.ThreeSort.Local.Obj.Lab
