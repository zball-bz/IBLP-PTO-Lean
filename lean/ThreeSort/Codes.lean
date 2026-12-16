import ThreeSort.Syntax

/-! Actual singleton coding, with no selector on the family sort.
The only lower comprehension instances used to decode the guards are
singletons at the two possible output types. -/
namespace GapStudy.ThreeSort

variable {M : Model}

def Realizes (k : Kind) (ρ : Env M) (p : Env M → Prop) : Prop :=
  ∃ y : M.Out k, ∀ x, M.belongs k x y ↔ p (ρ.bind k x)

def LowCA (M : Model) : Prop := ∀ k (p : Low) (ρ : Env M), Realizes k ρ (fun η => p.eval η)

structure Singles (M : Model) : Prop where
  nums : ∀ x, ∃ y, ∀ n, M.lower n y ↔ n = x
  reals : ∀ x, ∃ y, ∀ r, M.upper r y ↔ r = x

theorem LowCA.singles (h : LowCA M) : Singles M := by
  obtain ⟨n⟩ := M.num
  obtain ⟨r⟩ := M.real
  obtain ⟨a⟩ := M.fam
  constructor
  · intro x
    exact h .num (.eq 0 1) ⟨fun _ => x,fun _ => r,fun _ => a⟩
  · intro x
    obtain ⟨z,q⟩ := h .real (.realEq 0 1) ⟨fun _ => n,fun _ => x,fun _ => a⟩
    exact ⟨z,fun y => (q y).trans (Low.realEq_eval _ _ _)⟩

/-- In the numerical case a family contains exactly those reals
whose only member is x. A formula with a free family parameter
can express both checks without a bound family variable. -/
def Decodes (M : Model) : (k : Kind) → M.F → M.Val k → Prop
  | .real, c, x => ∀ r, M.upper r c ↔ r = x
  | .num, c, x => ∀ r, M.upper r c ↔ ∀ n, M.lower n r ↔ n = x

def isCode : Kind → ℕ → Low
  | .real, j => .all .real ((Low.elem 0 j).iff (Low.realEq 0 1))
  | .num, j => .all .real ((Low.elem 0 j).iff
      (.all .num ((Low.mem 0 0).iff (.eq 0 1))))

theorem check_code (k : Kind) (ρ : Env M) (j : ℕ) (x : M.Val k) :
    (isCode k j).eval (ρ.bind k x) ↔ Decodes M k (ρ.f j) x := by
  cases k <;> simp only [isCode,Low.eval,Low.iff_eval,Low.realEq_eval,Env.bind,cons,Decodes,Model.Val]

theorem Singles.exists_code (h : Singles M) (k : Kind) (x : M.Val k) :
    ∃ c, Decodes M k c x := by
  cases k with
  | real => exact h.reals x
  | num =>
    obtain ⟨r,a⟩ := h.nums x
    obtain ⟨c,b⟩ := h.reals r
    refine ⟨c,fun y => (b y).trans ?_⟩
    exact ⟨fun e => e.symm ▸ a,fun u => M.real_ext fun n => (u n).trans (a n).symm⟩

theorem Singles.unique_value (h : Singles M) {k : Kind} {c : M.F} {x y : M.Val k}
    (a : Decodes M k c x) (b : Decodes M k c y) : x = y := by
  cases k with
  | real => exact (b x).mp ((a x).mpr rfl)
  | num =>
    obtain ⟨r,u⟩ := h.nums x
    exact ((b r).mp ((a r).mpr u) x).mp ((u x).mpr rfl)

theorem unique_code {k : Kind} {x : M.Val k} {c d : M.F}
    (h : Decodes M k c x) (t : Decodes M k d x) : c = d := by
  apply M.fam_ext
  intro r
  cases k <;> exact (h r).trans (t r).symm

/-- This implication would be false for an arbitrary guard with two
possible inputs. The empty fiber uses just the nonempty family sort. -/
theorem pass_guard (h : Singles M) (k : Kind) (c : M.F) (b : Bool)
    (P : M.Val k → M.F → Prop) :
    (quantify b fun a => ∀ x, Decodes M k c x → P x a) ↔
      ∀ x, Decodes M k c x → quantify b (P x) := by
  cases b with
  | true =>
    exact ⟨fun t x u a => t a x u,fun t a x u => t x u a⟩
  | false =>
    constructor
    · rintro ⟨a,t⟩ x u
      exact ⟨a,t x u⟩
    intro t
    by_cases e : ∃ x, Decodes M k c x
    · obtain ⟨x,u⟩ := e
      obtain ⟨a,p⟩ := t x u
      exact ⟨a,fun y v => (h.unique_value u v) ▸ p⟩
    obtain ⟨a⟩ := M.fam
    exact ⟨a,fun x u => (e ⟨x,u⟩).elim⟩

#print axioms LowCA.singles
#print axioms check_code
#print axioms Singles.exists_code
#print axioms pass_guard
end GapStudy.ThreeSort
