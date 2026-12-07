import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputPayload
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeEdge

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Before saturation the buffer is the rest of the record. Once full, it is the stack scratch. -/
def OutputWindow (used ptr count : Nat) : Prop :=
  (used < 0x3618 ∧ ptr = 0x5510fa + used ∧ count = 0x3618 - used) ∨
  (used = 0x3618 ∧ ptr = 0x447bb0 ∧ count = 1024)

/-- Bytes outside a read's destination survive both the reply and resume forms of the engine edge. -/
theorem outsideOutputRead (source : ReachedSource) {h s w d u es c used}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (window : OutputWindow used c.args.arg2.toNat c.args.arg3.toNat) :
    ∀ a, 0x408000 ≤ a → a < 0x554728 → (a < c.args.arg2.toNat ∨ c.args.arg2.toNat + c.args.arg3.toNat ≤ a) →
      Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨task,entry,found,held,_⟩ := call_saved call pid
  have carries : Coverage.Carries task.phase entry := held.elim Or.inl (fun b => .inr (.inl b))
  obtain ⟨num,args,_⟩ := call_entry call pid found carries
  let Q (a : Nat) := 0x408000 ≤ a ∧ a < 0x554728 ∧ (a < c.args.arg2.toNat ∨ c.args.arg2.toNat+c.args.arg3.toNat ≤ a)
  have frame := carried_bytes source (Q := Q) (fun _ v => ⟨v.1,v.2.1⟩) inv step found carries (by
    unfold AvoidRel.SyscallWriteDisjoint
    rw [← num,nr,← args]
    have bound := Nat.min_le_left c.args.arg3.toNat Syscalls.Files.maxRwCount
    refine ⟨?_,fun i hi a => ?_⟩
    · rcases window with ⟨_,ptr,len⟩ | ⟨_,ptr,len⟩ <;> omega
    · rcases a.2.2 with lo | high <;> omega)
  exact fun a lo hi off => frame a ⟨lo,hi,off⟩

/-- Move the recorded payload and its speculative suffix through a real output read.
The observed piece may be empty on EOF, interruption, error, or a parked read. -/
theorem OutputPayload.pipeRead (source : ReachedSource) {h s w d u es c f id out piece}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (file : (Edge.mk s d u es).callFile c = some f) (target : f.target = .pipe id)
    (payload : OutputPayload s out (pipeContent s.external id))
    (window : OutputWindow (recordUsed out) c.args.arg2.toNat c.args.arg3.toNat)
    (size : piece.size = (c.result.getD 0).toNat)
    (observed : ∀ k, k < piece.size → piece.data[k]? = (pipeContent s.external id)[k]?) :
    OutputPayload u (out ++ piece) (pipeContent u.external id) ∧
      (c.result = some 0 → pipeContent u.external id = []) := by
  have count : c.args.arg3 ≠ 0 := by
    intro z
    rcases window with ⟨lt,_,len⟩ | ⟨_,_,len⟩ <;> rw [z] at len <;> change 0 = _ at len <;> omega
  have frame := outsideOutputRead source inv step call pid nr window
  obtain ⟨copied,used,fits,avail,leCopy,copy,keep,queue,res,pending,eof⟩ :=
    pipeReadEdge_of_source source inv step call pid nr count file target
  have usedEq : used = piece.size := by
    rw [size]
    cases eq : c.result with
    | none => exact pending eq
    | some n =>
      change used = n.toNat
      by_cases pos : 0 ≤ n
      · exact ((res n eq).1 pos).symm
      · rw [(res n eq).2 (by omega)]; omega
  refine ⟨?_,fun z => by rw [queue,eof z]; simp⟩
  rcases window with ⟨lt,buf,len⟩ | ⟨full,buf,len⟩
  · have old : recordUsed out = out.size := by unfold recordUsed at *; omega
    rw [old] at buf len
    apply payload.read (by omega)
    · exact fun a lo hi => frame a (by omega) (by omega) (.inl (by omega))
    · intro k hk
      rw [← buf,copy k (by omega),observed k hk]
    · have tail := payload.tail
      rw [old] at tail
      have after := tail.read (u := u) (consumed := used) avail
        (fun k hk => buf ▸ copy k hk) (fun k lo hi => by
          rw [← buf]
          exact keep _ (by omega) (by omega))
      rwa [← queue,usedEq] at after
  · have large : 0x3618 ≤ out.size := by unfold recordUsed at full; omega
    exact payload.discard large (fun a lo hi => frame a (by omega) (by omega) (.inr (by omega)))

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
