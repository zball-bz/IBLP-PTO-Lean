import GapBridge.TowerCode

/-! A single pair of first-order cap laws, parameterized by the height.
The base and the successor order, even at an internal height, are read
from fixed program indices. -/
namespace OmegaY.PTO.Gap.Tower
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second Raw Transfer Function
open Power
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop} {P : N → Prop}
  {B : RelN} {L Q H C J : ℕ} {f : N → N}

open GOneCalc (Mode slice slice_truth)
noncomputable section
def nextBlock (B : RelN) (x y : ℕ) := tower B (x.unpair.1+1) x.unpair.2 y
def baseAt (A : Raw W) (L : ℕ) (n : N) := fun x y => W L (A.pair n x) y
def stepBoard (A : Raw W) (L Q H : ℕ) (f : N → N) (n : N) : Board N :=
  ⟨baseAt A L n,baseAt A Q n,fun i x y => W H (A.pair n (A.pair i x)) y,
    fun x i => f (A.pair x i),W lessIndex⟩

theorem next_pr (hb : PrimrecRel B) : PrimrecRel (nextBlock B) :=
  uniform_tower hb (Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd

def start := fstIndex+sndIndex+lessIndex+1
def spec (L Q H C i : ℕ) : Mode :=
  if i < start then .direct i else
    match i-start with
    | 0 => .indexed L
    | 1 => .indexed Q
    | 2 => .indexed H
    | _ => .direct C
def sig (A : Raw W) (L Q H C : ℕ) (r : N) := slice (spec L Q H C) A r

theorem left (A : Raw W) (r : N) :
    sig A L Q H C r fstIndex = W fstIndex := by
  have a : fstIndex < start := by unfold start;omega
  simp [sig,slice,spec,a,Mode.interp]
theorem right (A : Raw W) (r : N) :
    sig A L Q H C r sndIndex = W sndIndex := by
  have a : sndIndex < start := by unfold start;omega
  simp [sig,slice,spec,a,Mode.interp]
theorem less (A : Raw W) (r : N) :
    sig A L Q H C r lessIndex = W lessIndex := by
  have a : lessIndex < start := by unfold start;omega
  simp [sig,slice,spec,a,Mode.interp]

theorem pack_eval (A : Raw W) (r : N) (k x y z : ℕ) (hx : x<10) (hy : y<10) (hz : z<10)
    (σ : ℕ → N) :
    (ternary k x y z).Real (sig A L Q H C r) P σ ↔
      sig A L Q H C r k (A.pair (σ x) (σ y)) (σ z) := by
  simp (disch := omega) only [ternary,Fml.Real,left,right,A.fst_graph,A.snd_graph,
    update_self,update_of_ne]
  constructor
  · rintro ⟨t,u,v,h⟩
    rw [u,v,A.pair_unpair]
    exact h
  exact fun a => ⟨_,(A.left_pair _ _).symm,(A.right_pair _ _).symm,a⟩

set_option maxHeartbeats 1000000 in
theorem translate_cap (A : Raw W) (r : N) (e : W C=fun x y => f x=y)
    (flag : Bool) (σ : ℕ → N) :
    (checkCap start (start+1) (start+2) (start+3) flag).Real (sig A L Q H C r) P σ ↔
    (stepBoard A L Q H f r).Cap (if flag then some (σ 0) else none) (σ 1) := by
  have a : sig A L Q H C r start = baseAt A L r := by simp [sig,slice,spec,Mode.interp]; rfl
  have b : sig A L Q H C r (start+1) = baseAt A Q r := by simp [sig,slice,spec,Mode.interp]; rfl
  have c : sig A L Q H C r (start+2) = baseAt A H r := by simp [sig,slice,spec,Mode.interp]; rfl
  have d : sig A L Q H C r (start+3) = W C := by simp [sig,slice,spec,Mode.interp]
  cases flag <;>
    simp (disch := decide) only [checkCap,condAt,real_arr,real_all,real_alt,pack_eval A,
      Fml.Real,update_of_ne,update_self,Board.Cap,Board.low,Board.accept,stepBoard,a,b,c,d,
      less,e,Bool.false_eq_true,if_true,if_false] <;>
    simp [baseAt]

def digitFn (u : ℕ) := digit u.unpair.1 u.unpair.2
theorem digitFn_pr : Primrec digitFn :=
  digit_pr.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

theorem standard_step (l : standard L=block B) (q : standard Q=nextBlock B)
    (h : standard H=peaks B) (r : ℕ) :
    stepBoard standardModel L Q H digitFn r=realBoard (tower B r) := by
  unfold stepBoard baseAt realBoard
  rw [l,q,h,standard_less]
  simp only [block,nextBlock,peaks,digitFn,show standardModel.pair=Nat.pair from rfl,
    Nat.unpair_pair]
  rfl

theorem cap_transfer [IsWellOrder ℕ B] (tr : Transfer standard W P) (A : Raw W)
    (l : standard L=block B) (q : standard Q=nextBlock B) (h : standard H=peaks B)
    (c : standard C=fun x y => digitFn x=y) (e : W C=fun x y => f x=y) (r : N) :
    ∀ u x, (stepBoard A L Q H f r).Cap u x := by
  have all (v : Bool) (x y : N) :
      (stepBoard A L Q H f r).Cap (if v then some x else none) y := by
    let F := checkCap start (start+1) (start+2) (start+3) v
    have pure : (all' 0 (all' 1 F)).Pure := pure_cap .. 
    have g := slice_truth tr (spec L Q H C) A _ pure (by
      intro t σ
      rw [real_all];intro i;rw [real_all];intro j
      apply (translate_cap (L:=L) (Q:=Q) (H:=H) standardModel t c v _).mpr
      rw [standard_step l q h]
      exact cap _ _) r
    rw [real_all] at g
    have d := g x
    rw [real_all] at d
    have use := (translate_cap (L:=L) (Q:=Q) (H:=H) (P:=P) A r e v _).mp (d y)
    simpa using use
  intro u y
  cases u with
  | none => exact all false y y
  | some x => exact all true x y

end
#print axioms cap_transfer
end OmegaY.PTO.Gap.Tower
