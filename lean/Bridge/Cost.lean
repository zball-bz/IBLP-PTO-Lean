import Bridge.Transport

/-! A uniform bound on the number of iBLP moves for one Y move
is impossible. The proof covers both iBLP conventions, even when
the sequence of indices can depend on the whole input. -/
namespace GapStudy.Transport
open IBLP IBLP.WF030 IBLP.Shift Ordinal OneY.PairPTO
variable {X T : Diagram} {A : Type} {r : A → A → Prop} {F : Rule}

/-- Both interfaces can erase at most one line per step. -/
def StandardRule (f : Rule) := f = op ∨ f = fs

theorem erase (h : Sound X) (n : ℕ) : X.length ≤ (op X n).length + 1 := by
  have a := (h.nested (Nat.zero_le n)).length_le
  rw [IBLP.zero,List.length_dropLast] at a
  omega

theorem length_bound (h : Sound X) (a : StandardRule F) (w : List ℕ) :
    X.length ≤ (run F X w).length + w.length := by
  induction w generalizing X with
  | nil => simp [run]
  | cons n t ih =>
    have step : Sound (F X n) ∧ X.length ≤ (F X n).length+1 := by
      rcases a with rfl|rfl
      · exact ⟨h.next n,erase h n⟩
      refine ⟨h.ofPath (fs_path h n),?_⟩
      cases n with
      | zero => rw [fs_zero,←IBLP.zero];exact erase h 0
      | succ j => rw [fs_succ];exact erase h _
    have l := ih step.1
    rw [List.length_cons]
    change _ ≤ (run F (F X n) t).length + _
    omega

theorem shortest_prefix (h : Sound X) (a : T <+: X) :
    ∃ u : List ℕ, run op X u = T ∧ run fs X u = T ∧ u.length + T.length = X.length ∧
      ∀ f, StandardRule f → ∀ v, run f X v = T → u.length ≤ v.length := by
  obtain ⟨w,rfl⟩ := a
  have eq : run fs (T++w) (List.replicate w.length 0) = T := by
    clear h
    induction w using List.reverseRecOn with
    | nil => simp [run]
    | append_singleton ys x ih =>
      rw [List.length_append,List.length_singleton,←List.append_assoc]
      unfold run at *
      rw [List.replicate_succ,List.foldl_cons,fs_zero,List.dropLast_concat]
      exact ih
  refine ⟨_,TR.trim T w,eq,?_,?_⟩
  · simp [Nat.add_comm]
  intro f s v e
  have l := length_bound h s v
  rw [e,List.length_append] at l
  rw [List.length_replicate]
  omega

def Late (r : A → A → Prop) (seq : ℕ → A) :=
  ∀ a, ∃ N, ∀ n, N ≤ n → r a (seq n)

def Long (T : Diagram) := ∀ m : ℕ, ∃ k, m < (op T k).length

theorem long_one : Long IBLP.B := by
  intro m
  refine ⟨m+2,?_⟩
  rw [Weak.sparse]
  change m < Bands.a (m+1)
  rw [Bands.X_len]
  have q := Nat.mul_le_mul_left (m+1+1) (by omega : 1 ≤ m+1+2)
  omega

theorem long_omega : Long J := by
  intro m
  exact ⟨m+2,by rw [J_full,F_len];omega⟩

/-- The target can be any fixed diagram. The claim does not assume
that there is an edge to it, so the realizability of the specific
examples is verified separately below. -/
theorem unbounded (p : Path D T) (g : Long T) (e : r ≃r priorTo T)
    (seq : ℕ → A) (l : Late r seq) (z : A) (m : ℕ) :
    ∃ N, ∀ n, N ≤ n → ∀ f, StandardRule f → ∀ u,
      run f (e (seq n)).val u = (e z).val → m < u.length := by
  obtain ⟨k,w⟩ := g ((e z).val.length+m)
  have t := sound030.ofPath p
  have ne : T ≠ [] := by
    intro h
    have r := des_lt t ((sound030.order (below_path p (e z)) p).mpr (e z).property.2)
    exact (show 0 ≤ R (e z).val from bot_le).not_gt (r.trans_eq ((congrArg IBLP.Shift.R h).trans rank_empty))
  let y : Beneath T := ⟨op T k,(fromD (p.next k (t.always k))).1,t.smaller ne k⟩
  obtain ⟨a,ha⟩ := e.surjective y
  obtain ⟨N,b⟩ := l a
  refine ⟨N,?_⟩
  intro n d f s u eq
  have low := e.map_rel_iff.mpr (b n d)
  rw [ha] at low
  let j := e (seq n)
  have q := below_path p j
  have high := des_lt t ((sound030.order q p).mpr j.property.2)
  have down : R (op T k)<R j.val :=
    des_lt (sound030.ofPath q) ((sound030.order (below_path p y) q).mpr low)
  have size := (Weak.nested_cut p q down.le high).length_le
  have cost := length_bound (sound030.ofPath q) s u
  change run f j.val u = _ at eq
  rw [eq] at cost
  omega

def oneLetter : OneY.Numeric.GeneratedExpr :=
  ⟨(ZeroY.Expr.seed 0).take 1,0,OneY.Numeric.path_take _ _⟩

theorem one_delete (n : ℕ) :
    OneY.Numeric.expand (seedWord n).val 0 = oneLetter.val := by
  exact ZeroY.Expr.ext (OneY.Numeric.expandValues_zero (seedWord n).val.values (seedWord n).val.legal)

theorem one_late : Late OneY.Numeric.GeneratedLt seedWord := by
  intro s
  obtain ⟨N,h⟩ := (alpha_cofinal 0 _).mp (rho_lt_alpha s)
  exact ⟨N,fun n l => (typein_lt_typein _).mp (h.trans_le (seedRank_strict.monotone l))⟩

noncomputable def omegaLetter := OmegaY.PTO.child (OmegaY.PTO.root 0) 0

theorem omega_delete (n : ℕ) : OmegaY.PTO.child (OmegaY.PTO.root n) 0 = omegaLetter := by
  apply Subtype.ext
  apply Subtype.ext
  change (OmegaY.Expansion.Dynamics.next _ 0).val =
    (OmegaY.Expansion.Dynamics.next (OmegaY.PTO.root 0).val 0).val
  rw [OmegaY.Expansion.Dynamics.next_zero,OmegaY.Expansion.Dynamics.next_zero]
  rfl

theorem omega_late : Late OmegaY.PTO.Before OmegaY.PTO.root := by
  intro s
  obtain ⟨N,h⟩ : ∃ n, OmegaY.PTO.rho s < OmegaY.PTO.b n := by
    by_contra! a
    exact (OmegaY.PTO.rho_lt s).not_ge ((OmegaY.PTO.seeds_cofinal 0).2
      (by rintro _ ⟨n,rfl⟩;exact a n))
  exact ⟨N,fun n l => (typein_lt_typein _).mp (h.trans_le (OmegaY.PTO.b_strict.monotone l))⟩

def LongRun (X Y : Diagram) (m : ℕ) :=
  Generated op X Y ∧ Generated fs X Y ∧
    ∀ f, StandardRule f → ∀ u, run f X u = Y → m < u.length

theorem one_cost (e : OneMap) (m : ℕ) :
    ∃ N, ∀ n, N ≤ n → LongRun (e (seedWord n)).val (e oneLetter).val m := by
  obtain ⟨N,g⟩ := unbounded Path.belowB long_one e _ one_late oneLetter m
  refine ⟨N,fun n d => ?_⟩
  have l := OneY.Numeric.expand_lt (seedWord n).val 0 (by simp [seedWord,ZeroY.Expr.seed])
  rw [one_delete] at l
  have p := one_runs e ((rho_lt_iff oneLetter (seedWord n)).mp
    ((typein_lt_typein OneY.Numeric.GeneratedLt).mpr l))
  exact ⟨p.1,p.2,g n d⟩

theorem omega_cost (e : OmegaMap) (m : ℕ) :
    ∃ N, ∀ n, N ≤ n → LongRun (e (OmegaY.PTO.root n)).val (e omegaLetter).val m := by
  obtain ⟨N,g⟩ := unbounded J_path long_omega e _ omega_late omegaLetter m
  refine ⟨N,fun n d => ?_⟩
  have l := OmegaY.PTO.child_lt (OmegaY.PTO.root n) (by simp) 0
  rw [omega_delete] at l
  have p := omega_runs e ((OmegaY.PTO.rho_lt_iff _ _).mp l)
  exact ⟨p.1,p.2,g n d⟩

#print axioms length_bound
#print axioms shortest_prefix
#print axioms one_delete
#print axioms omega_delete
#print axioms one_cost
#print axioms omega_cost
end GapStudy.Transport
