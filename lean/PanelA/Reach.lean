import PanelA.Intermediate

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Every trial is backed by a finite op-history from a child of
030. Validity of the history is recoverable at the standard numbers
from the actual Sound proof. -/
open Encodable History IBLP IBLP.WF030

theorem exec_rec : Primrec₂ (fun n w => encode (run op (op IBLP.D n) (nums w))) :=
  Primrec₂.mk (Primrec.encode.comp ((PR.history PR.op_pr).comp
    (PR.op_pr.comp (Primrec.const IBLP.D) Primrec.fst) (nums_rec.comp Primrec.snd)))

abbrev execute := lift₂ exec_rec.to_comp
theorem execute_def : DefBinary execute := lift₂_def _
@[simp] theorem execute_std (n w : ℕ) :
    execute genuine n w=encode (run op (op D n) (nums w)) := eval_lift₂ _ _ _

def Reach (A : World) (x : A.N) := ∃ n w, execute A n w=x
def Live (A : World) (s : A.N) := Route A s ∧ Covers A s ∧ Reach A (raw A s)
theorem Reach_def {Γ : Context} {x : Value Γ} (h0 : Term Γ x) :
    Def Γ (fun A w => Reach A (x A w)) := by
  unfold Reach
  route_form

theorem Live_def {Γ : Context} {s : Value Γ} (h0 : Term Γ s) :
    Def Γ (fun A w => Live A (s A w)) := by
  unfold Live
  route_form


def proper (T : Diagram) := ∃ n, Path (op D n) T
theorem proper.path {T} (h : proper T) : Path D T := by
  obtain ⟨n,p⟩ := h
  exact (Path.single _ _ (sound030.always n)).trans p
theorem proper.step {T} (h : proper T) (i : ℕ) : proper (op T i) :=
  let ⟨n,g⟩ := h
  ⟨n,g.next i ((sound030.ofPath h.path).always _)⟩
theorem proper.prefix {S T} (h : proper T) (t : S <+: T) : proper S :=
  let ⟨n,g⟩ := h
  ⟨n,g.trans (Path.ofPrefix t)⟩

theorem reach_std {x : ℕ} : Reach genuine x ↔ ∃ T : Diagram, x=encode T ∧ proper T := by
  constructor
  · rintro ⟨n,w,rfl⟩
    exact ⟨_,execute_std n w,n,(sound030.next n).paths.mp ⟨_,rfl⟩⟩
  rintro ⟨T,rfl,n,h⟩
  obtain ⟨l,rfl⟩ := (sound030.next n).paths.mpr h
  exact ⟨n,encode l,by rw [execute_std,read_nums]⟩

theorem reach_lit {T} : Reach genuine (encode T) ↔ proper T := by
  rw [reach_std]
  exact ⟨by rintro ⟨u,d,g⟩;rwa [encode_injective d],fun h => ⟨_,rfl,h⟩⟩

theorem Reach.canonical {A : World} {x : A.N} (h : Reach A x) : Canonical A x := by
  obtain ⟨n,w,rfl⟩ := h
  exact (by
    apply Arith.transfer (P:=fun A => ∀ n w, normalize A (execute A n w)=execute A n w)
    · route_form
    intro n w; rw [execute_std,norm_std,diagram_encode] :
      ∀ n w, normalize A (execute A n w)=execute A n w) n w

theorem reach_next (A : World) : ∀ x n, Reach A x → Reach A (act A x n) := by
  apply Arith.transfer (P:=fun A => ∀ x n, Reach A x → Reach A (act A x n))
  · route_form
  intro x n h
  obtain ⟨T,rfl,t⟩ := reach_std.mp h
  rw [act_std,diagram_encode,reach_lit]
  exact t.step n

theorem reach_take (A : World) : ∀ x n, Reach A x → Reach A (take A x n) := by
  apply Arith.transfer (P:=fun A => ∀ x n, Reach A x → Reach A (take A x n))
  · route_form
  intro x n h
  obtain ⟨T,rfl,t⟩ := reach_std.mp h
  rw [take_std,diagram_encode,reach_lit]
  exact t.prefix (List.take_prefix _ _)

#print axioms reach_next
#print axioms reach_take

end
end GapStudy.ThreeSort.Local.Arith.Moves
