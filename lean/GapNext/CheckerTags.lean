import GapNext.CheckerRead

/-! Compile the array addresses to numeric expressions. Witness names are also requested as addresses so any successful finite size check covers them. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


noncomputable section
namespace Build
def same (x y : Addr) := Gate.atom (.pair (.const 0) (.pair x y))
def rel (i x y : Addr) := Gate.atom (.pair (.const 1) (.pair i (.pair x y)))
def numeral (x : Addr) := Addr.succ (.pair (.const 0) x)

def agreement : Gate :=
  let v := Addr.coord Addr.row
  (same (v 0) (v 0)).and
  (((same (v 0) (v 1)).imp (same (v 1) (v 0))).and
    (((same (v 0) (v 1)).imp ((same (v 1) (v 2)).imp (same (v 0) (v 2)))).and
      ((same (v 0) (v 1)).imp ((same (v 2) (v 3)).imp
        ((rel (v 4) (v 0) (v 2)).iff (rel (v 4) (v 1) (v 3)))))))

theorem same_eval (x y : Addr) :
    (same x y).eval R e r B ↔ Same R B (x.value R e r) (y.value R e r) := Iff.rfl
theorem rel_eval (i x y : Addr) :
    (rel i x y).eval R e r B ↔ Atom R B (i.value R e r) (x.value R e r) (y.value R e r) := Iff.rfl
theorem numeral_value (x : Addr) : (numeral x).value R e r=numer R (x.value R e r) := rfl

theorem agreement_eval : agreement.eval R e r B ↔ Coherent R B r := by
  simp only [agreement,Gate.eval,Gate.eval_imp,Gate.eval_iff,same_eval,rel_eval,Addr.coord_value,
    Addr.value,Coherent]

variable (C : Schema)

def addr (p : Formula) (σ : ℕ → Addr) :=
  Addr.pair (.const 2) (.pair (.const (C.id p)) (.tuple C.arity σ))
def holds (p : Formula) (σ : ℕ → Addr) := Gate.atom (addr C p σ)
def witness (p : Formula) (σ : ℕ → Addr) :=
  Addr.succ (.pair (.succ (.const (C.id p))) (.tuple C.arity σ))
def reserve (t : Addr) := (Gate.atom t).imp (Gate.atom t)

def decode (R : Raw W) (e r : N) (σ : ℕ → Addr) (i : ℕ) := (σ i).value R e r
theorem addr_value (p : Formula) (σ : ℕ → Addr) :
    (addr C p σ).value R e r=C.loc R p (decode R e r σ) := by
  simp only [addr,Addr.value,Addr.tuple_value]
  rfl
theorem holds_eval (p : Formula) (σ : ℕ → Addr) :
    (holds C p σ).eval R e r B ↔ C.Holds R B p (decode R e r σ) := by
  rw [holds,Gate.eval,addr_value]
  rfl
theorem witness_value (p : Formula) (σ : ℕ → Addr) :
    (witness C p σ).value R e r=C.fresh R p (decode R e r σ) := by
  simp only [witness,Addr.value,Addr.tuple_value]
  rfl
theorem reserve_eval (t : Addr) : (reserve t).eval R e r B := by
  rw [reserve,Gate.eval_imp]
  exact id
theorem reserve_fit (t : Addr) (v : (reserve t).fits R e r m) :
    W lessIndex (t.value R e r) m := v.1

theorem decode_update (σ : ℕ → Addr) (t : Addr) (i : ℕ) :
    decode R e r (update σ i t)=update (decode R e r σ) i (t.value R e r) := by
  funext j
  by_cases p : j=i
  · subst j;simp [decode]
  simp [decode,p]

def env := Addr.coord (Addr.left .row)

theorem decode_env : decode R e r env=values R r := by
  funext i
  exact Addr.coord_value _ _

#print axioms agreement_eval
end Build
end
end GapStudy.GapNext.Ceiling.Checker
