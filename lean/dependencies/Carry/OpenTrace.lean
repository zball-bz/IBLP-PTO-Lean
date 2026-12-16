/-
Proofs adapted from BareGap/Trace in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Formalize arbitrary prefix widths and keep the width parameter in every state.
-/
import Carry.OpenFire

namespace OneY.PairPTO.Window.Relax.Serial.Wide
open ACA ACA.Geo ACA.Geo.Mixed Encodable
open ACA.Geo.Mixed.Standard (unpack num unpack_num)
open Scripts (Cmd Box Program read pack read_pack cut cutB cutB_pack legal primrec_read primrec_cutB)
variable {d m n z t l h c u i j k x y a p : ℕ} {D : Scores}

theorem done (p : (Serial.board d m).mark z) (w : Serial.work d z t 0) :
    (board d).Drop (state m z) (state m t) := by
  obtain ⟨n,D,rfl,_⟩ := valid p
  obtain ⟨q,l,e,b⟩ := w
  have nil := List.length_eq_zero_iff.mp e
  subst q
  change cutB _ _ (some (unpack _)) = _ at b
  have live : (Serial.board d m).mark t := by
    obtain ⟨a,q,y⟩ := p
    refine ⟨a ++ [encode (q,l)],[],?_⟩
    change Sort.run _ _ _ = _
    rw [Sort.run_append,finishB,encodek,Option.bind_some]
    change cutB _ _ (trace d m a q) = _
    rwa [y]
  rw [unpack_num] at b
  have z := cutB_pack (d+1) l (some (n,D))
  rw [Option.map_some,b,cut,Option.bind_some] at z
  change some _ = (if l < n then some (l,D) else none).map _ at z
  split at z
  · next lt =>
    rw [Option.map_some] at z
    have eq : t = num d l D := (Denumerable.encode_ofNat t).symm.trans
      (congrArg encode (Option.some.inj z))
    subst t
    refine ⟨(marked _ _ _).mpr live,by rw [width,width]; unfold lift; omega,?_⟩
    intro i a x y edge
    obtain ⟨k,r,h,rfl,rfl,rfl,b,u,v,p,q⟩ := at_edge edge
    exact pay b u (v.trans lt) p q
  contradiction

theorem next (p : (Serial.board d m).mark z) (w : Serial.work d z t (h+1)) :
    ∃ u, (board d).Fire RawModel.full (d+1) (state m z) u ∧ (board d).work u (state m t) h := by
  obtain ⟨n,D,rfl,g⟩ := valid p
  obtain ⟨q,l,e,b⟩ := w
  induction q using List.reverseRecOn with
  | nil => simp at e
  | append_singleton a i _ =>
    simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at e
    obtain ⟨c,u,k,j⟩ := i
    let i : Cmd := (c,u,k,j)
    have y : cutB (d+1) l (runB (d+1) a
        (fireB (d+1) i (some (pack (d+1) (n,D))))) = some (unpack t) := by
      simpa only [unpack_num,runB,List.foldr_append,List.foldr_cons,List.foldr_nil] using b
    have eq := fireB_pack (d+1) i (some (n,D))
    rw [Option.map_some,Serial.fire,Option.bind_some] at eq
    by_cases ok : legal (d+1) i (n,D)
    · rw [if_pos ok,Option.map_some] at eq
      let E := update d D c u k j
      let v := num d (n+(u-c)) E
      have fireEq : fireB (d+1) i (some (unpack (num d n D))) = some (unpack v) := by
        unfold v
        rw [unpack_num,unpack_num]
        exact eq
      have good : (Serial.board d m).mark v := by
        obtain ⟨f,s,run⟩ := p
        refine ⟨f,i :: s,?_⟩
        change fireB _ _ (trace d m f s) = _
        rw [run,fireEq]
      refine ⟨_,fire g ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 good,(working ..).mpr ⟨a,l,e,?_⟩⟩
      rw [eq] at y
      rw [show unpack v = _ from unpack_num d (n+(u-c)) E]
      exact y
    rw [if_neg ok,Option.map_none] at eq
    rw [eq] at y
    have nil : runB (d+1) a none = none := by
      simpa only [Option.map_none,run_none] using runB_pack (d+1) a none
    rw [nil] at y
    contradiction


theorem rules (d : ℕ) : (board d).Rules RawModel.full (d+1) (advance d) := by
  refine ⟨fun z _ => shape d z,?_,?_,?_⟩
  · rintro z t g ⟨e,r⟩
    obtain ⟨w,t⟩ := (Serial.rules d z.unpair.1).beginRun _ _ g r
    exact ⟨_,e,t⟩
  · intro z t g h
    obtain ⟨e,r⟩ := h
    have v := done (d:=d) (m:=z.unpair.1) (z:=z.unpair.2) (t:=t.unpair.2) g r
    rwa [unpacked, e,unpacked] at v
  intro z t h g w
  obtain ⟨e,r⟩ := w
  have v := next (d:=d) (m:=z.unpair.1) (h:=h) (z:=z.unpair.2) (t:=t.unpair.2) g r
  rwa [unpacked,e,unpacked] at v

#print axioms rules
end OneY.PairPTO.Window.Relax.Serial.Wide
