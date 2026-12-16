import PanelCell.Trace

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable History IBLP.WF030
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem basic_pr : Primrec₂ (fun k i => encode ((blockAt k).basic i)) :=
  Primrec₂.mk (Primrec.encode.comp (PR.shifted_pr.comp (X_rec.comp Primrec.fst)
    (send_rec.comp Primrec.fst Primrec.snd)))
theorem full_pr : Primrec₂ (fun k i => encode ((blockAt k).full i)) :=
  Primrec₂.mk (Primrec.encode.comp (PR.enhanced_pr.comp (X_rec.comp Primrec.fst)
    (send_rec.comp Primrec.fst Primrec.snd)))

abbrev basic := lift₂ basic_pr.to_comp
abbrev full := lift₂ full_pr.to_comp
abbrev rowAt (A : World) (k i j : A.N) := row A (done A k i) (φ A k i+j)
abbrev keeps (A : World) (k n b : A.N) := tagged A (basic A k n) (φ A k b)
theorem basic_def : DefBinary basic := lift₂_def _
theorem full_def : DefBinary full := lift₂_def _
theorem rowAt_def {Γ : Context} {k i j : Value Γ} (h0 : Term Γ k) (h1 : Term Γ i) (h2 : Term Γ j) :
    Term Γ (fun A ctx => rowAt A (k A ctx) (i A ctx) (j A ctx)) := by
  unfold rowAt
  route_form

theorem keeps_def {Γ : Context} {k n b : Value Γ} (h0 : Term Γ k) (h1 : Term Γ n) (h2 : Term Γ b) :
    Def Γ (fun A ctx => keeps A (k A ctx) (n A ctx) (b A ctx)) := by
  unfold keeps
  route_form


@[simp] theorem basic_std (k n : ℕ) : basic genuine k n=encode ((blockAt k).basic n) := eval_lift₂ _ _ _
@[simp] theorem full_std (k n : ℕ) : full genuine k n=encode ((blockAt k).full n) := eval_lift₂ _ _ _
@[simp] theorem keeps_std (k n b : ℕ) :
    keeps genuine k n b ↔ (blockAt k).retains n b := by
  rw [keeps,tagged_std,basic_std,read_code,φ_std];rfl

theorem rowAt_std {k i j : ℕ} (d : Verified genuine k)
    (p : (blockAt k).P ≤ i) (_v : i<(blockAt k).X.length) (l : j≤((blockAt k).pad i).length) :
    rowAt genuine k i j=encode ((blockAt k).rowAt i j) := by
  have a := (verified_std d).1
  rw [rowAt,row_std,rowCode,done_std,History.diagram_encode,add_std,φ_std]
  exact congrArg encode ((a.lookup p l le_rfl).trans (a.point p l))

theorem marks_keep (A : World) : ∀ k s i x y b, Gate A k s → Route A s → P A k ≤ i →
    i<size A (X A k) → Cell A (row A (X A k) i) x y b →
    tagged A (row A (X A k) i) b → Ray A s y y b → edge A s x y → keeps A k i b := by
  apply Arith.transfer (P:=fun A => ∀ k s i x y b, Gate A k s → Route A s → P A k ≤ i →
    i<size A (X A k) → Cell A (row A (X A k) i) x y b →
    tagged A (row A (X A k) i) b → Ray A s y y b → edge A s x y → keeps A k i b)
  · route_form
  intro k s i x y b g w l h u m a f
  rw [le_std,P_std] at l
  rw [lt_std,size_std] at h
  rw [cell_std,row_std,rowCode,read_code] at u
  rw [tagged_std,row_std,rowCode,read_code] at m
  rw [keeps_std]
  have d := ((real_block g).source l h.le).sh
  exact Ordinary.retain w g l h m ((u.paired d).trans f.qeq.symm) (u.after d) a


structure Scan (A : World) (s r k t : A.N) : Prop where
  work : Work A s r
  got : Receipt A s k t
  blue : Blue A s k t
  room : nxt A s<size A (X A k)
  row : row A (X A k) (nxt A s)=r
  retain : ∀ x y b, Cell A r x y b → slot A s y=0 → keeps A k (nxt A s) b

theorem Scan_iff {A : World} {s r k t : A.N} : Scan A s r k t ↔
    (Work A s r) ∧
    (Receipt A s k t) ∧
    (Blue A s k t) ∧
    (nxt A s<size A (X A k)) ∧
    (row A (X A k) (nxt A s)=r) ∧
    (∀ x y b, Cell A r x y b → slot A s y=0 → keeps A k (nxt A s) b) := by
  constructor
  · intro t;exact ⟨t.work,t.got,t.blue,t.room,t.row,t.retain⟩
  rintro ⟨v0,v1,v2,v3,v4,v5⟩
  exact ⟨v0,v1,v2,v3,v4,v5⟩

theorem Scan_def {Γ : Context} {s r k t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) (h2 : Term Γ k) (h3 : Term Γ t) :
    Def Γ (fun A ctx => Scan A (s A ctx) (r A ctx) (k A ctx) (t A ctx)) := by
  simp only [Scan_iff]
  route_form

theorem Work.scan (d : Work A s r) (w0 : Tack A s u) (l : Live A u) (g : Gate A k u)
    (p : Receipt A s k t) (v : Blue A s k t) (row0 : row A (raw A u) (nxt A s)=r) :
    Scan A s r k t := by
  have b := l.1.stem.bounded _ w0.last.right
  have h := b.trans_lt g.limit
  have t := initial_trans _ _ _ _ g.sub (drop_initial A _)
  have z := (initial_facts _ _ _ t).2.2 _
    ((zero_bound _ _).trans_lt w0.last.lt) b
  have q := z.symm.trans row0
  refine ⟨d,p,v,h,q,?_⟩
  intro x y b c e
  obtain ⟨u,m⟩ := d.red x y b c e
  have a := p.src.1
  exact marks_keep _ _ _ _ _ _ _ g l.1 p.cap h (by rw [q];exact c) (by rw [q];exact u)
    (w0.early.ray a m (a.stem.below m.active.1)) (w0.keep a.stem (d.arrows _ _ _ c))

#print axioms Work.scan

end
end GapStudy.ThreeSort.Local.Arith.Moves
