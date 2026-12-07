import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.Advance
import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.HeaderCells

namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

theorem classifier {l ds0 H0 p pages first} {a : Anchor l ds0 H0 p pages first} {c ds x}
    (e : Entry a 11 36 0x40202b c ds x) (rules : LocalRules)
    (size : Fread.size c = 1) (dst : Fread.dst c = c.rsp + 27)
    (cfg : CheckpointConfigAt x.machine (readerSp l ds0+104))
    (cont : ∀ {d now y}, Entry a 13 37 0x40204c d now y → LocalWord 28 d →
      memLoad d.mem (d.rsp+27) 8 = 0 → CheckpointConfigAt y.machine (readerSp l ds0+104) →
      Next l now finalPin) : Next l ds finalPin := by
  have upper : c.rsp.toNat+24 ≤ (Fread.dst c).toNat := by
    rw [dst,show (c.rsp+27).toNat = c.rsp.toNat+27 from toNat_add_ofNat e.item.room.window.high (i:=27) (by decide)]; omega
  apply e.afterRead rules (body:=Fn.read_checkpoint.b11 place_read_checkpoint) rfl
    (.inl ⟨27,by decide,dst,size ▸ (by decide)⟩)
  intro now y o rs post fr ag run only
  have walk11 {u} (step : (block 11 (Fn.read_checkpoint.b11 place_read_checkpoint) o.values o.store []).blockStep image = .next u) :=
    blockWalk (b:=11) rfl (by check_file_body Fn.read_checkpoint.b11) (by decide +kernel) step
  by_cases one : word o.values 0 = 1
  · obtain ⟨w,go,keep⟩ := count11Full o.values o.store [] one
    have regs := HeaderRegs.tests keep (changed:=[]) (fun _ _ => rfl) (by decide)
    have kept : RegistersKeptBut [2,19] o.values w :=
      fun i hi => keep i (fun mem => hi (List.mem_cons_of_mem 2 mem))
    obtain ⟨slotEq,wr⟩ := e.item.returnSlot post regs
    obtain ⟨args,step,move⟩ := fread12Call w o.store [] wr
    rw [enterRead] at step
    have walk12 := blockWalk (b:=12) rfl (by check_file_body Fn.read_checkpoint.b12) (by decide +kernel) step
    apply advance e rules post fr ag run only upper one HeaderCall.group .group regs kept move
      ((walk11 go).trans walk12) (T:=fun d => LocalWord 28 d ∧ memLoad d.mem (d.rsp+27) 8 = 0 ∧
        ∀ s : KernelState, s.external = d.mem → CheckpointConfigAt s (readerSp l ds0+104)) _
      (fun en h => cont en h.1 h.2.1 (h.2.2 _ en.mem.symm))
    intro k result
    obtain ⟨pc,item⟩ := e.item.groupEntry size result one regs move
    let d := laterCall 0x40204c w args k
    have sp : d.rsp = c.rsp := move.2.2.2.2.1.trans slotEq
    have bytes : KeptBytes k d.mem [(c.rsp,8)] := by rw [←slotEq]; exact KeptBytes.store ..
    refine ⟨pc,item,⟨move.2.1,?_⟩,?_,?_⟩
    · change word args 7 = word args 4+36
      rw [move.1,move.2.2.2.2.1]; bv_omega
    · change memLoad d.mem (d.rsp+27) 8 = 0
      rw [sp]
      exact (pushLocalLoad e.item result bytes (off:=27) (bits:=8) (by decide) (by decide) (by decide)).trans
        (classifierByte e.item size dst result one)
    · intro s mem
      have base : readerSp l ds0+104 = c.rsp+200 := by rw [show c.rsp = _ from e.regs.rsp]; bv_omega
      rw [base] at cfg ⊢
      apply configAfterLocal e.item result bytes _ e.mem.symm mem cfg
      rw [dst,size,show (c.rsp+27).toNat = c.rsp.toNat+27 from toNat_add_ofNat e.item.room.window.high (i:=27) (by decide)]
      change _ + 1 ≤ _; omega
  · obtain ⟨w,go,keep⟩ := count11Short o.values o.store [] one
    exact short e rules post fr ag run only upper one keep (walk11 go)

theorem fromClassifier (rules : LocalRules)
    (group : ∀ {l ds0 H0 p pages first} {a : Anchor l ds0 H0 p pages first} {d ds x},
      Entry a 13 37 0x40204c d ds x → LocalWord 28 d →
      memLoad d.mem (d.rsp+27) 8 = 0 → CheckpointConfigAt x.machine (readerSp l ds0+104) →
      Next l ds finalPin) : Segment (headerEntry .classifier) finalPin := by
  rintro l ds ⟨x,t,ds0,H0,p,pages,n,o,rs,c0,c,atT,ctx,origin,site,owner,cc,apart,
    opened,nz,fst,reads,item,mem,pc,regs,entered,shape,path,gs,source,size,dst,cfg⟩ _
  let anchor : Anchor l ds0 H0 p pages c0 := ⟨ctx,origin,site,owner,cc,apart,n,o,rs,opened,nz,fst⟩
  have ent := enterRead 11 0x40202b c.args c.mem
  cases Option.some.inj (entered.symm.trans ent)
  exact classifier (a:=anchor) ⟨atT,reads,item,mem,pc,regs,shape,path,gs,source⟩ rules size dst cfg group

end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
