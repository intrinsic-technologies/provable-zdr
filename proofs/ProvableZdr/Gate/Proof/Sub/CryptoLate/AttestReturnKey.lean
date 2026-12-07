import ProvableZdr.Gate.Proof.Sub.CryptoLate.AttestReturnFrame
import ProvableZdr.Gate.Proof.Sub.CryptoLate.SeedAtEncoder
import ProvableZdr.Gate.Proof.Sub.CryptoLate.EncoderKeyFrame
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.EntryWire

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls Contracts.Wire CallSetup Sub.AttestIoctl Standards.SECG.ECC

/-- The monitor's attestation key is the scalar in the gate after a document reply. -/
def AttestReturnKey : Prop :=
  ∀ {h s w d u es c key raw doc}, AttestReturnEdge MachineInv h s w d u es c →
    raw ∈ (installed.nsm.observe ⟨s,d,u,es⟩).2 → document raw = some doc →
    (monAt installed h).session.phase = .nsm key → bytesAt u 0x451040 key

private theorem drawn_at_ioctl {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (nr : c.nr = 16) : DrawnScalarAt h s 0x451040 := by
  have args := Pid1Entries.mainStackPremises
  have issued : SavedEntryIssue := GateContract.savedEntryIssue
  have trace := Pid1Crypto.attest_header_of_operands args.coverage args.machine issued
    (fun inv sel pc _ => AttestWalk.attest_load_143 sessionAtEncoder inv sel pc) edge nr
  obtain ⟨p,pending,num,_⟩ := trace.pending
  obtain ⟨before,issue,delay,path,tag,wait,_⟩ :=
    Receive.attest_ioctl_saved_operands args.coverage args.machine issued edge.inv p pending num
  have src : Invariant installed (before ++ issue :: delay) s w := path ▸ edge.inv
  obtain ⟨pre,load,tail,cut,mark,frame,_⟩ := attest_ioctl_frame_cut (base := 0x451040) (count := 32)
    (by decide) src tag args.coverage (measured_wrapper_entry_push args.coverage args.machine (by decide)) wait
  obtain ⟨v,snap⟩ := src.prefix pre.length load (by simp [cut])
  have atLoad : Invariant installed pre load.before v := by simpa [cut,List.append_assoc] using snap
  obtain ⟨_,_,active,pc⟩ := parentInstruction_source mark
  obtain ⟨front,a,steps,_,_,_,start,invA,selA,exec,_,_,_,solo,pcA,rspA,rbxA,_,_,first⟩ :=
    AttestWalk.encoder_start sessionAtEncoder atLoad active pc
  have draw : Key.SeedDrawn := Key.seedDrawn args.retAligned args.liveFrames args.coverage Key.attestReturnOrigin
    Crypto.secretKeyFromBytesAtCall Crypto.p256Certificate
  obtain ⟨seed,pk,size,seen,valid,data⟩ := drawn_at_encoder args.retAligned args.liveFrames draw invA selA pcA
  have whole : h = front ++ (steps ++ load :: tail ++ issue :: delay) := by
    rw [path,cut,start]; simp [List.append_assoc]
  refine ⟨seed,pk,size,whole ▸ Key.draws_prefix seen,valid,?_⟩
  obtain ⟨task,found,_⟩ := edge.inv.endpoint.pid1Process.task
  have anchor := edge.inv.endpoint.refined.machine.images.gateBssReadable (addr := 0x451040) found
    (by decide) (by decide)
  apply ReadParts.bytesAt_keep data ⟨_,anchor⟩
  intro j hj
  have read := Receive.gateByte_of_bytesAt data j hj
  rw [frame.byte ⟨j,size ▸ hj⟩,read]
  exact encoder_keeps_key exec (start ▸ atLoad) solo pcA rspA rbxA first pc _ (by omega) _ read

/-- Rejected retries cannot be the valid scalar copied by the gate. The only
remaining draw is the one that put the monitor into its NSM phase. -/
private theorem drawn_matches_phase {h s w d u es c seed pk key}
    (edge : AttestReturnEdge MachineInv h s w d u es c)
    (seen : seed ∈ (rxAt installed h).draws) (valid : Hpke.publicKey seed = some pk)
    (phase : (monAt installed h).session.phase = .nsm key) : seed = key := by
  obtain ⟨pre,later,nonce,bad,split,started,empty,_,edges,bound,invalid,order⟩ :=
    Pid1Crypto.attestRetryOrigin_proof edge
  rw [split,Pid1Crypto.draws_append,empty,List.nil_append] at seen
  rw [split] at phase
  rcases order with rejected | ⟨chosen,k,accepted,size,decoded⟩
  · rw [Pid1Crypto.retry_drawing started edges bound invalid rejected] at phase
    contradiction
  · rw [Pid1Crypto.retry_accepted started edges bound invalid accepted size decoded] at phase
    cases phase
    rw [accepted,List.mem_append,List.mem_singleton] at seen
    rcases seen with badSeed | eq
    · simp [Hpke.publicKey,Keys.publicKey,(invalid seed badSeed).2] at valid
    · exact eq

theorem attestReturnKey : AttestReturnKey := by
  intro h s w d u es c key raw doc edge seen _ phase
  have nr : c.nr = 16 := by
    rcases edge.number with nr | nr
    · exact nr
    · rw [nsm_silent (e := ⟨s,d,u,es⟩) (Pid1Crypto.draw_log Pid1Crypto.retry_census edge nr)] at seen
      simp at seen
  obtain ⟨seed,pk,_,draw,valid,stored⟩ := drawn_at_ioctl edge nr
  have eq := drawn_matches_phase edge draw valid phase
  exact eq ▸ attest_return_retains_bytes edge stored

end ProvableZdr.Gate.Proof.Sub.CryptoLate
