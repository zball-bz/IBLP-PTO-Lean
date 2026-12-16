import ZThree.SeatEntry
import ZThree.LowTurns
import PanelRoot.Build
import IBLPHistory.Countable

/-! Logical readback after the finite construction. The numerical
construction and its generic interpretation are kept separate, so
an individual fixed child can be checked independently. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space Arith.Moves

def CompleteBuild (j : ℕ) : Prop :=
  ∀ {M : Model} [_root_.Countable M.R] [_root_.Countable M.F]
    {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D} {P : Obj D}
    (E : Arena W K j) {H : Gauge W K P E.G} {v : Generic W K P} {θ ψ : Query}
    {f : ℕ → Space D} [Reports H ψ],
    Plays E.truth H v θ → Answers E.truth v E.G θ ψ → v.Enough E.G θ [ψ] →
    Stations H θ ψ (j+1) f →
    ∀ h a s, Build (digits D E.truth) (j+1) h a s → E.good (raw (digits D E.truth) s)

variable {j : ℕ} {X : IBLP.Diagram}

theorem CompleteBuild.certifies (c : CompleteBuild j)
    (m : ∀ A : Arith.World, ∃ h a s, Build A (j+1) h a s ∧
      Live A s ∧ initial A (Arith.diagram A X) (raw A s))
    {M : Model} [_root_.Countable M.R] [_root_.Countable M.F]
    {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    (E : Arena W K j) : Certified W X := by
  obtain ⟨P,force⟩ := E.data.forcing
  let H : Gauge W K P E.G := ⟨force,E.rule.set,fun _ l => E.rule.numbers l⟩
  obtain ⟨θ,ψ,f,p,a,b,v,e⟩ := actual_reflection E.truth H E.data
  letI : Reports H ψ := reports_of a
  obtain ⟨h,i,s,r,u,l⟩ := m (digits D E.truth)
  have q := c E (plays_of E.truth p v) (answers_of a v θ) e b h i s r
  exact E.rule.certified (E.earlier_prefix u.2.2.canonical q l)

theorem CompleteBuild.child (c : CompleteBuild j)
    (m : ∀ A : Arith.World, ∃ h a s, Build A (j+1) h a s ∧
      Live A s ∧ initial A (Arith.diagram A X) (raw A s)) :
    History.CountableSemantic (j+1) X := by
  intro M _ _ _ _ t p A
  obtain ⟨D,l,e,W,K,k⟩ := prepared_arithmetic A t
  obtain ⟨R,G,q⟩ := good_set k.toWorking
  let E : Arena W K j := ⟨k,p,R,G,q⟩
  rw [←e]
  exact (c.certifies m E).terminates k.schemas

theorem CompleteBuild.reads (c : CompleteBuild j)
    (live : ∀ (A : Arith.World) {h a s}, Build A (j+1) h a s → Live A s)
    (family : ∀ (A : Arith.World) (u : ℕ), ∃ h a s, Build A (j+1) h a s ∧
      initial A (Arith.diagram A (IBLP.op (IBLP.op IBLP.D (j+2)) u)) (raw A s)) :
    History.Reads (j+1) (Fragments.point j) := by
  apply History.reads_of_countable
  intro u
  apply c.child
  intro A
  obtain ⟨h,a,s,p,l⟩ := family A u
  exact ⟨h,a,s,p,live A p,l⟩

#print axioms CompleteBuild.certifies
#print axioms CompleteBuild.child
#print axioms CompleteBuild.reads
end GapStudy.ThreeSort.Local.Obj.Lab
