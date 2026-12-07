import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.GameGroup
import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.Finish
import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.Group
namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Mallocng.ScratchDepth.Interior Basic Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

section
variable {l ds0 H0 p pages first} {a : Anchor l ds0 H0 p pages first} {c ds x}
    {e : Entry a 13 37 0x40204c c ds x} {now z o rs w args seek}

open Llama2c.ReadCheckpoint.CheckpointEntryStages

theorem seekGame {D : Nat} (s : AtSeek e now z o rs w args seek) (rules : LocalRules)
    (cont : ∀ {q y mid log v tell}, AtTell s q y mid log v tell → ReaderGame l (ReaderBudget.ftell l D) y) :
    ReaderGame l (ReaderBudget.fseek l D) z := by
  have r := s.running
  have argsEq := congrArg Call.args s.caller
  change seek.caller.args = args at argsEq
  rw [←argsEq] at r
  apply fseekGame rules s.frame s.agree r s.only s.ready s.inputs.same s.inputs.regs s.pc s.path s.sent a.apart
    (reserve:=ReaderBudget.b15 l D)
  intro front y mid log post fr ag run only path sent
  have slotEq : slot mid.values = seek.caller.rsp := by unfold slot; rw [post.1.1.2.1]; bv_omega
  have view := (timerSeekReturn s.ready post.1 s.inputs.sys).2.2.1
  have wr : Writable code mid.store (slot mid.values) 8 := by rw [slotEq]; exact Musl.Stdio.Exit.writableOfSpace view s.inputs.slot
  obtain ⟨v,step,move⟩ := ftellCall mid.values mid.store [] wr
  rw [enterFtell] at step
  have walk := boundedBlock (b:=15) rfl (by check_file_body Fn.read_checkpoint.b15) (by decide +kernel) (by decide +kernel) step
  apply playWalk (b:=ReaderBudget.ftell l D) (ftellThread v) (fun _ => rfl)
    (fun _ _ _ _ _ => rfl) _ (prefixStart fr ag run only) walk (.refl _)
  intro q z k reach elapsed
  obtain ⟨m,time,rfl⟩ := pushRetime elapsed
  let mid' : Fdopen.Out := {mid with store:=m}
  have result := fseekPostTime post time
  obtain ⟨push,desc,ready,id,pos,len,zero⟩ := timerTellReady s.ready result.1 s.inputs.sys s.inputs.rbx s.inputs.slot move
  let tell : Ftell.Activation := ⟨tellCall mid'.values v m,_,desc⟩
  obtain ⟨pref,ex,atZ,noentry,ag',run',only',phys,pipe,kern⟩ := reach
  have old : mid.store = y.machine.external := (running_relation ag run).store
  have new : tell.caller.mem = z.machine.external := (running_relation ag' run').store
  have bytes := KeptBytes.store mid.store (slot mid.values) (0x402077 : Ptr)
  have room : ∀ r ∈ ([(slot mid.values,8)] : List Range), r = (0x417324,4) ∨ InDest (readerSp l ds0) r.1 r.2 96 := by
    intro r h; obtain rfl := List.mem_singleton.mp h
    apply Or.inr; apply Or.inl
    rw [slotEq,show seek.caller.rsp = _ from s.inputs.regs.rsp]
    constructor
    · exact Nat.le_refl _
    · have floor := fr.statics.floor
      change (readerSp l ds0 - BitVec.ofNat 64 96).toNat + 8 ≤ (readerSp l ds0 - BitVec.ofNat 64 48).toNat
      rw [rsp_sub_toNat (by omega),rsp_sub_toNat (by omega)]; omega
  have et : TimersExpired (memStore mid.store (slot mid.values) (0x402077 : Ptr)) z.machine.external := by rw [←new]; exact elapsed
  have kb : KeptBytes y.machine.external (memStore mid.store (slot mid.values) (0x402077 : Ptr)) [(slot mid.values,8)] := by rw [←old]; exact bytes
  have next := rules.ofKeptBytesGlobal l (ds':=q) (s':=z.machine) fr kb room et
    pref ex atZ noentry ⟨phys,pipe⟩ kern
  have pc : tell.caller.ret = 0x402077 := by
    change memLoad (memStore m _ _) (word v 4) 64 = _
    rw [move.2.1]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ push
  apply cont (q:=q) (mid:=mid') (log:=log) (v:=v) (tell:=tell)
  exact ⟨result,move,rfl,ready,id.trans s.id,pos.trans s.length,len.trans s.length,
    zero,pc,next.1,ag',run',only',next.2.1 path,next.2.2 sent⟩
end
end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
