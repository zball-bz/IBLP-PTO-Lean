import PanelFlight.Series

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


/-! Quantification over actual boards uses bounded displayed codes.
All arities of the internal member index are permitted. -/
def AtStage (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D) (θ ψ : Query)
    (d : Obj D) (V : M.N) (γ β h : Obj D) (n : M.N) :=
  ∃ c, before c β ∧ ∃ z, before z c ∧ SequenceAt t d V n h (actualCode c z) ∧
    Pilot t v G θ ψ (actualCode c z) (laterRow (digits D t) (sheet d) V n) c γ β h

theorem at_stage_iff : AtStage t v G θ ψ d V γ β h n ↔
    ∃ c s, SequenceAt t d V n h s ∧
      Pilot t v G θ ψ s (laterRow A (sheet d) V n) c γ β h := by
  constructor
  · rintro ⟨c,_,z,_,a,b⟩
    exact ⟨_,_,a,b⟩
  rintro ⟨c,s,a,b⟩
  obtain ⟨z,m,_,rfl⟩ := b.pay
  exact ⟨c,b.bound,z,m,a,b⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem cert_series {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Numeric H τ (fun u => series (digits D t) (a0 u) (a1 u) (a2 u)) :=
  op3 (t:=t) series
    (Arith.Moves.chain_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2

theorem cert_laterRow {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Numeric H τ (fun u => Arith.Moves.laterRow (digits D t) (a0 u) (a1 u) (a2 u)) :=
  op3 (t:=t) Arith.Moves.laterRow
    (Arith.Moves.laterRow_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2


theorem cert_SequenceAt (p : Datum H τ x) (q : Numeric H τ a) (m : Numeric H τ b)
    (r : Datum H τ y) (s : Datum H τ z) :
    Ground H τ (fun w => SequenceAt t (x w) (a w) (b w) (y w) (z w)) := by
  have h : Ground H τ (fun w =>
      sheet (z w)=series A (sheet (x w)) (a w) (b w) ∧ Along t (x w) (z w) ∧
      ∀ i : (A).N, i<b w →
        let r := laterRow A (sheet (x w)) (a w) i
        let l := nxt A (sheet (x w))+i
        Arith.Moves.on A (sheet (z w)) l ∧
        At (y w) (pos (x w) (pivot A r)) (pos (z w) l) ∧
        (hot A (sheet (z w)) l → J (z w) l=Branch.trim (pos (x w) (center A r)) (y w))) :=
    by dsimp only;row_form
  exact Ground.cast h fun _ _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun p => ⟨p.code,p.kept,p.points⟩⟩

variable [Reports H ψ] {u1 w1 : X → Obj D}

theorem cert_Pilot (p : Datum H τ x) (q : Numeric H τ a)
    (m : Datum H τ y) (l : Datum H τ z) (k : Datum H τ u1) (g : Datum H τ w1) :
    Statement H τ (fun v θ _ i =>
      Pilot t v G θ ψ (x i) (a i) (y i) (z i) (u1 i) (w1 i)) := by
  have f : Statement H τ (fun v θ _ i =>
      RowLabel t (x i) (a i) (y i) (Branch.trim (pos (x i) (pivot A (a i))) (w1 i)) ∧
      At (w1 i) (pos (x i) (pivot A (a i))) (y i) ∧
      Branch.Reach v G θ ψ (pos (x i) (minPt A (a i))) (pos (x i) (pivot A (a i)))
        (z i) (u1 i) (w1 i) ∧ Cert v G θ (y i) (exitSlot t (x i) (a i)) (x i)) := by row_form
  exact f.congr fun _ _ _ _ _ _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun y => ⟨y.color,y.map,y.route,y.pay⟩⟩

theorem cert_AtStage (p : Datum H τ x) (q : Numeric H τ a)
    (l : Datum H τ y) (k : Datum H τ z) (g : Datum H τ u1) (m : Numeric H τ b) :
    Statement H τ (fun v θ _ i => AtStage t v G θ ψ (x i) (a i) (y i) (z i) (u1 i) (b i)) := by
  unfold AtStage
  row_form

#print axioms cert_AtStage

end GapStudy.ThreeSort.Local.Obj.Lab
