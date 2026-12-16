/-
Adapted from Carry/FreeTrace.lean and its cited sources in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here all initial prices are
strictly earlier positions. Each component uses the same fixed width.
-/
import GapNext.JFire

namespace GapStudy.GapNext.SpineOrder
open OneY.PairPTO OneY.PairPTO.Window.Relax OneY.PairPTO.Window.Relax.Serial
open OneY.PairPTO.Window.Relax.Priority
open Ordinal
variable {d m n j i k x y z t a l s c u : ℕ} {D E F : Scores}
open ACA ACA.Geo ACA.Geo.Mixed Encodable
open ACA.Geo.Mixed.Standard (unpack num unpack_num)
open Scripts (Cmd Box Program read pack cut cutB cutB_pack legal primrec_read primrec_cutB)

variable {h : ℕ}
theorem eval_ready {p : List ℕ} (q : eval (1+1) p (some (SpineOrder.root m)) = some (n,D)) :
    Clean 1 0 n D := by
  induction p using List.reverseRecOn generalizing n D with
  | nil =>
    change some (SpineOrder.root m) = _ at q
    cases q
    exact seed_clean _
  | append_singleton p i ih =>
    have a : finish (1+1) i (eval (1+1) p (some (SpineOrder.root m))) = some (n,D) := by
      simpa only [eval,List.foldl_append,List.foldl_cons,List.foldl_nil] using q
    cases e : eval (1+1) p (some (SpineOrder.root m)) with
    | none => rw [e,finish_none] at a; contradiction
    | some w =>
      obtain ⟨k,E⟩ := w
      rw [e] at a
      exact (ih e).round ((round_iff (a := (n,D)) (b := (k,E))).mpr ⟨i,a⟩)

theorem valid (p : (grid m).mark z) :
    ∃ n D, z = num 1 n D ∧ Clean 1 0 n D := by
  obtain ⟨a,b,t⟩ := p
  have eq : (run (1+1) b (eval (1+1) a (some (SpineOrder.root m)))).map (pack (1+1)) =
      some (unpack z) := by
    rw [← runB_pack,← evalB_pack]
    exact t
  cases e : eval (1+1) a (some (SpineOrder.root m)) with
  | none => rw [e,run_none] at eq; contradiction
  | some w =>
    obtain ⟨k,E⟩ := w
    rw [e] at eq
    cases g : run (1+1) b (some (k,E)) with
    | none => rw [g] at eq; contradiction
    | some y =>
      obtain ⟨n,D⟩ := y
      rw [g,Option.map_some] at eq
      obtain ⟨_,u⟩ := run_sound g
      refine ⟨n,D,?_,(eval_ready e).prepare u⟩
      exact ((congrArg encode (Option.some.inj eq)).trans (Denumerable.encode_ofNat z)).symm

theorem done (p : (grid m).mark z) (w : work 1 z t 0) :
    (grid m).Drop z t := by
  obtain ⟨n,D,rfl,_⟩ := valid p
  obtain ⟨q,l,e,b⟩ := w
  have nil := List.length_eq_zero_iff.mp e
  subst q
  change cutB _ _ (some (unpack _)) = _ at b
  have live : (grid m).mark t := by
    obtain ⟨a,q,y⟩ := p
    refine ⟨a ++ [encode (q,l)],[],?_⟩
    change Transcript.run m 0 _ = _
    rw [Transcript.run_append,finishB,encodek,Option.bind_some]
    change cutB _ _ (past m a q) = _
    rwa [y]
  rw [unpack_num] at b
  have z := cutB_pack (1+1) l (some (n,D))
  rw [Option.map_some,b,cut,Option.bind_some] at z
  change some _ = (if l < n then some (l,D) else none).map _ at z
  split at z
  · next lt =>
    rw [Option.map_some] at z
    have eq : t = num 1 l D := (Denumerable.encode_ofNat t).symm.trans
      (congrArg encode (Option.some.inj z))
    subst t
    refine ⟨live,by rw [width,width]; exact lt,?_⟩
    intro i a x y edge
    obtain ⟨k,r,h,l,u,v,p,q,rfl⟩ := Serial.of_edge (m:=0) edge
    exact Serial.to_edge (m:=0) h l u (v.trans lt) p q
  contradiction

theorem next (p : (grid m).mark z) (w : work 1 z t (h+1)) :
    ∃ u, (grid m).Fire RawModel.full 1 z u ∧ work 1 u t h := by
  obtain ⟨n,D,rfl,g⟩ := valid p
  obtain ⟨q,l,e,b⟩ := w
  induction q using List.reverseRecOn with
  | nil => simp at e
  | append_singleton a i _ =>
    simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at e
    obtain ⟨c,u,k,j⟩ := i
    let i : Cmd := (c,u,k,j)
    have y : cutB (1+1) l (runB (1+1) a
        (fireB (1+1) i (some (pack (1+1) (n,D))))) = some (unpack t) := by
      simpa only [unpack_num,runB,List.foldr_append,List.foldr_cons,List.foldr_nil] using b
    have eq := fireB_pack (1+1) i (some (n,D))
    rw [Option.map_some,Serial.fire,Option.bind_some] at eq
    by_cases ok : legal (1+1) i (n,D)
    · rw [if_pos ok,Option.map_some] at eq
      let E := update 1 D c u k j
      let v := num 1 (n+(u-c)) E
      have fireEq : fireB (1+1) i (some (unpack (num 1 n D))) = some (unpack v) := by
        unfold v
        rw [unpack_num,unpack_num]
        exact eq
      have good : (grid m).mark v := by
        obtain ⟨f,s,run⟩ := p
        refine ⟨f,i :: s,?_⟩
        change fireB _ _ (past m f s) = _
        rw [run,fireEq]
      refine ⟨v,firing g ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 good,a,l,e,?_⟩
      rw [eq] at y
      rw [show unpack v = _ from unpack_num 1 (n+(u-c)) E]
      exact y
    rw [if_neg ok,Option.map_none] at eq
    rw [eq] at y
    have nil : runB (1+1) a none = none := by
      simpa only [Option.map_none,run_none] using runB_pack (1+1) a none
    rw [nil] at y
    contradiction

theorem rules (m : ℕ) : (grid m).Rules RawModel.full 1 (Sort.step (1+1)) := by
  refine ⟨fun z _ => shape _ z,?_,fun _ _ => done,fun _ _ _ => next⟩
  intro z t _ p
  have e (z) : encode (unpack z) = z := Denumerable.encode_ofNat _
  obtain ⟨i,a⟩ := Sort.step_iff (a := unpack z) (b := unpack t) |>.mp (by rwa [e,e])
  unfold finishB at a
  cases k : decode (α := Program) i with
  | none => rw [k] at a; contradiction
  | some u =>
    rw [k,Option.bind_some] at a
    exact ⟨_,u.1,u.2,rfl,a⟩

#print axioms rules
end GapStudy.GapNext.SpineOrder

