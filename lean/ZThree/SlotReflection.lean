import ZThree.SlotWitness

/-! Horizontal reflection for the actual programs at every
required external slot. No assumption of full elementarity at a
selected high position is made. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space Clock Terms
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A B : Space D} {P G a : Obj D} {φ ψ : Query} {H : Gauge W K P G}
    {C : Spec H} {n r : ℕ} {R : Cell D}

def Supplies (H : Gauge W K P G) (φ ψ : Query) (n : ℕ) (R : Cell D) (t : Obj D) :=
  ∀ A, level A=t → W.has (ordinal A) → High W K (ordinal A) →
    ∀ B, A ≤ B → W.has (ordinal B) → High W K (ordinal B) →
      MatchesAt H φ n R (level B) →
      ∀ v : Generic W K P, v.mirror G φ ψ A B id (tag D n)

theorem supply_at (w : Prepared W (r+1) K) (t : Engine.Tests G ψ C.request)
    (n : ℕ) (l : n≤r+1) (h : Price W (max 1 n) R)
    (m : Require W K (r+1) (MatchesAt H φ n R)) :
    Require W K (r+1) (Supplies H φ ψ n R) := by
  obtain ⟨Y⟩ := double_price C.requestStmt φ (tag_mem D n)
  refine (m.and w.toWorking (pickup_requirement w h l Y)).weaken ?_
  rintro _ _ ⟨e,k⟩ A rfl u a B j z b v _
  exact reflects t Y e v u a z b j k

structure Stations (H : Gauge W K P G) (φ ψ : Query) (r : ℕ) (f : ℕ → Space D) : Prop where
  present : ∀ n, W.has (ordinal (f n))
  high : ∀ n, High W K (ordinal (f n))
  strict : ∀ m n, m<n → f m < f n
  horizontal : ∀ m n, m<n → ∀ i, i≤r → ∀ v : Generic W K P,
    v.mirror G φ ψ (f m) (f n) id (tag D i)

theorem high_reflect [_root_.Countable M.R] [_root_.Countable M.F]
    (w : Prepared W (r+1) K) (e : Engine.Implements G φ C.row)
    (t : Engine.Tests G ψ C.request) (b : InitialStable H φ) (u : W.has a) :
    ∃ f, Stations H φ ψ (r+1) f ∧ ∀ n, Sub a (level (f n)) := by
  obtain ⟨F,k,d⟩ := build_tower w e b (n:=r+2) le_rfl
  have p : Require W K (r+1) (fun z =>
      ∀ i ∈ List.range (r+2), Supplies H φ ψ i (F i) z) := by
    refine Require.for_list w.toWorking _ _ ?_
    intro i y
    have l := List.mem_range.mp y
    exact supply_at w t i (by omega) (k i l) (d.weaken fun _ _ s => s i l)
  obtain ⟨f,h,l⟩ := (d.and w.toWorking p).sequence w u
  refine ⟨f,⟨fun _ => (h _).1,fun _ => (h _).2.1,l,?_⟩,fun _ => (h _).2.2.1⟩
  intro m n j i a v
  have y := h m
  have z := h n
  have t : i<r+2 := by omega
  exact y.2.2.2.2 i (List.mem_range.mpr t) _ rfl y.1 y.2.1 _ (l m n j).1
    z.1 z.2.1 (z.2.2.2.1 i t) v

theorem activate [_root_.Countable M.R] [_root_.Countable M.F]
    (C : Spec H) (s : ∀ φ, Engine.Implements G φ C.row → InitialStable H φ)
    (w : Prepared W (r+1) K) :
    ∃ φ ψ f, Engine.Implements G φ C.row ∧ Engine.Tests G ψ C.request ∧
      Stations H φ ψ (r+1) f ∧ ∃ v : Generic W K P, v.Enough G φ [ψ] := by
  obtain ⟨φ,e⟩ := C.program
  obtain ⟨ψ,t⟩ := C.asking
  obtain ⟨f,h,_⟩ := high_reflect w e t (s φ e) H.numbers.omega
  obtain ⟨v,_,k⟩ := Generic.enough H H.force.empty φ [ψ]
  exact ⟨φ,ψ,f,e,t,h,v,k⟩

#print axioms high_reflect
#print axioms activate
end GapStudy.ThreeSort.Local.Obj.Lab
