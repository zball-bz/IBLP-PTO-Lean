import YNext.TreeBridge
import YNext.TicketRowLedger

namespace YNext.TreeBook.Table.Ledger
open OmegaY
open OmegaY.PTO (Table Word Price old old_lt old_ge old_strict old_cut Stem stem_bump bump_degree bump_coeff_same)
open OmegaY.PTO.Table hiding Ledger Start InBand ticket_complete
open Row (bump)
open scoped Classical
noncomputable section
variable {F G : Frame} {K r n k i x y z a c u v L : ℕ} {M : Table K} {j l b : Fin K}
  {s t H : Word K} {D : Ledger F r n M} {E : Ledger G r n M}

/-! Push and ticket provenance for the finite leaf ledger. The
proof of label transport and the ensuing uses condition specialize
TableReceiptStep and TableNative, Phyrion1343/WO-PTO-Lean,
b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0. -/

theorem available (D : Ledger F r n M) : D.FitsIn F.width := fun _ _ => Fin.isLt _

namespace Disciplined
variable (d : D.Disciplined) (w : Readdress F G K F.width)

def push : Ledger G r n M := d.toClean.push w D.available d.nest

theorem labels_push : (d.push w).Labels := by
  intro i j s x k b t y ir kr a g e
  apply d.labels ir kr a g
  exact le_antisymm (le_of_not_gt fun l => (w.mono l (D.T _ _ _ _).isLt).ne e.symm)
    (le_of_not_gt fun l => (w.mono l (D.T _ _ _ _).isLt).ne e)

theorem moved : (d.push w).Disciplined :=
  ⟨d.toClean.push_clean w D.available d.nest,d.toClean.push_nested w D.available d.nest,
    d.labels_push w⟩

theorem uses {a : Fin G.width} (e : (d.push w).Uses x a) :
    ∃ z, D.Uses x z ∧ a=w.col z := by
  rcases e with ⟨xn,rfl|⟨i,j,s,y,ir,q,rfl,rfl⟩⟩
  · exact ⟨D.C x,⟨xn,.inl rfl⟩,rfl⟩
  exact ⟨D.T i j s y,⟨xn,.inr ⟨i,j,s,y,ir,q,rfl,rfl⟩⟩,rfl⟩

theorem preserved (h : D.Foreign k c H j) : (d.push w).Foreign k c H j :=
  ⟨h.last,h.absent,h.foreign⟩

theorem stationary (c : ℕ) (f : ∀ a, a<D.C c → w.Unchanged a) :
    D.Fixed (d.push w) c :=
  d.toClean.push_fixed w D.available d.nest c f

end Disciplined

theorem degree_last (e : b.val+1=K) : degree b=0 := by unfold degree;omega

theorem last_beta (D : Ledger F r n M) (e : b.val+1=K) :
    D.beta k H c b=bump (D.row k H c b) 0 := by rw [beta,degree_last e]

theorem at_level (D : Ledger F r n M) (q : Payment r n M c u k H) (j : Fin K) :
    InBand K k (D.row k H c j) :=
  let p := D.live_exact q.kr q.cu q.un q.pay j
  ⟨D.band q.kr p,D.stem q.kr p⟩

theorem at_cut (D : Ledger F r n M) (p : Payment r n M c u k H) (e : b.val+1=K) :
    F.arrow (D.row k H c b) (D.C c).val (D.C u).val := by
  have v := D.exact_path p.kr p.cu p.un p.pay b e
  rw [degree_last e] at v
  obtain ⟨a,o,k₀⟩ := LastRow.of_ready v.normal v.src
  have h : a=D.row k H c b := Row.ext fun i => bump_coeff_same k₀ (Nat.zero_le _)
  have m : Occurs F (D.C c) (D.row k H c b) := h ▸ o.occurs
  exact v.demand m

#print axioms Disciplined.moved
#print axioms at_cut
end
end YNext.TreeBook.Table.Ledger
