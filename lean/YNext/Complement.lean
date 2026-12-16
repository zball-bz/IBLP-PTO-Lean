import YNext.Locate

/-! An explicit self-embedding of the whole strict 02 segment into
the complement of the 1-Y image. The same map preserves every
strict numbered seed cut. Consequently all these complements have
the full order type of the corresponding physical segment. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

variable {T : Diagram} {x y : Below}

def omitMap (x : Below) : Below :=
  ⟨(locate x).out,(fromD (locate x).path).1,
    (raw_lt (locate x).path Path.belowB).mp ((locate x).high.trans (Tower.strict_block _))⟩

theorem omit_skips (x : Below) : inImage (omitMap x)=false :=
  (misses (locate x).low (x:=omitMap x) (locate x).left (locate x).right).2

theorem omit_lt (x : Below) : Shift.R x.val<Shift.R (omitMap x).val := (locate x).increase

theorem omit_strict (l : Shift.R x.val<Shift.R y.val) :
    Shift.R (omitMap x).val<Shift.R (omitMap y).val := (locate x).higher (locate y) l

theorem increasing : StrictMono (fun d => Shift.R (Bands.X d)) :=
  strictMono_nat_of_lt_succ band_strict

theorem omit_seed (x : Below) (d : ℕ) :
    Shift.R (omitMap x).val<Shift.R (Bands.X d) ↔ Shift.R x.val<Shift.R (Bands.X d) := by
  refine ⟨(omit_lt x).trans,fun h => ?_⟩
  have l := le_of_not_gt (fun e => h.not_ge ((locate x).earlyD _ e))
  exact (locate x).high.trans_le (increasing.monotone l)

def omitEmbedding : priorTo IBLP.B ↪r priorTo IBLP.B := by
  letI := order_below Path.belowB
  apply RelEmbedding.ofMonotone omitMap
  intro a b h
  exact (raw_lt (locate a).path (locate b).path).mp
    (omit_strict (x:=a) (y:=b)
      ((raw_lt (below_path Path.belowB a) (below_path Path.belowB b)).mpr h))

def missing (T : Diagram) (x : Beneath T) := ∀ s, translate s ≠ x.val

theorem away (x : Below) : missing IBLP.B (omitMap x) := by
  intro s h
  have q := (inImage_iff (omitMap x)).mpr ⟨s,Subtype.ext h⟩
  rw [omit_skips] at q
  contradiction

structure Segment (T : Diagram) : Prop where
  valid : Path D T
  upper : Shift.R T≤Shift.R IBLP.B
  closed : ∀ x : Below, Shift.R x.val<Shift.R T → Shift.R (omitMap x).val<Shift.R T

namespace Segment
variable (c : Segment T)
include c

theorem below_T (x : Beneath T) : Shift.R x.val<Shift.R T :=
  (raw_lt (below_path c.valid x) c.valid).mpr x.property.2

def raw (x : Beneath T) : Below := ⟨x.val,x.property.1,
  (raw_lt (below_path c.valid x) Path.belowB).mp ((c.below_T x).trans_le c.upper)⟩

def skip (x : Beneath T) : {y : Beneath T // missing T y} :=
  ⟨⟨(omitMap (c.raw x)).val,(omitMap (c.raw x)).property.1,
    (raw_lt (below_path Path.belowB _) c.valid).mp (c.closed _ (c.below_T x))⟩,away (c.raw x)⟩

def embed : priorTo T ↪r Subrel (priorTo T) (missing T) := by
  letI := order_below c.valid
  apply RelEmbedding.ofMonotone c.skip
  intro x y h
  exact omitEmbedding.map_rel_iff'.mpr (show priorTo IBLP.B (c.raw x) (c.raw y) from h)

theorem wo : IsWellOrder {y : Beneath T // missing T y} (Subrel (priorTo T) (missing T)) := by
  letI := order_below c.valid
  infer_instance

theorem complement : @Ordinal.type _ (Subrel (priorTo T) (missing T)) c.wo=Shift.R T := by
  letI := order_below c.valid
  letI := c.wo
  rw [←strict_rank c.valid]
  apply le_antisymm
  · apply Ordinal.type_le_iff'.mpr
    exact ⟨⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩⟩
  exact Ordinal.type_le_iff'.mpr ⟨c.embed⟩

end Segment

theorem full : Segment IBLP.B :=
  ⟨Path.belowB,le_rfl,fun x _ => below (omitMap x)⟩

theorem each (d : ℕ) : Segment (Bands.X d) :=
  ⟨Bands.std _,(Tower.strict_block _).le,fun x => (omit_seed x _).mpr⟩

theorem complementary :
    @Ordinal.type _ (Subrel (priorTo IBLP.B) (missing IBLP.B)) full.wo=Shift.R IBLP.B ∧
    ∀ d, @Ordinal.type _ (Subrel (priorTo (Bands.X d)) (missing (Bands.X d))) (each d).wo=
      Shift.R (Bands.X d) :=
  ⟨full.complement,fun d => (each d).complement⟩

#print axioms omitEmbedding
#print axioms omit_seed
#print axioms complementary
end YNext.Book
