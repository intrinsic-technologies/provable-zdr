import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointOffset

namespace ProvableZdr.Llama2c.ReadCheckpoint.AtOffset
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Llama2c.Calls Mallocng

theorem expired {m k id pos} (h : AtOffset m id pos) (times : TimersExpired m k) : AtOffset k id pos := by
  induction times with
  | refl => exact h
  | expire tm hf ht _ _ ih =>
    obtain ⟨table,entry,sel,slot,desc⟩ := h
    exact ih ⟨table,entry,sel,slot,expiredKernel_static _ _ _ desc (.inl ⟨id,rfl⟩) _ _ _ _ _ hf ht⟩

private theorem tableAfter {m k} (times : TimersExpired m k) :
    k.currentFileTable? = m.currentFileTable? := by
  induction times with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem afterTimerRead {a o rs id pos} (h : AtOffset a.caller.mem id pos)
    (fd : a.fd=3) (p : ReadFile.timerSpec.post a o rs) (ready : ReadFile.TimerReady a) :
    ∃ n, n≤ReadRequest.requested a.caller ∧ n≤a.size-pos ∧
      (word o.values 0).toNat=min n (word a.caller.args 2).toNat ∧ AtOffset o.store id (pos+n) := by
  obtain ⟨start,nominal,prior,core,finalTimes,sameOut⟩ := p
  have vals := congrArg (fun x : X86Proofs.CFG.Output Value KernelData Reg.count => x.values) sameOut
  change o.values = nominal.values at vals
  rw [vals]
  obtain ⟨table,entry,selected,slot,description⟩ := h
  have num : a.source.file.file.descriptor=3 := a.source.descriptor.trans (fd ▸ rfl)
  have root := a.source.file.file.descriptorPresent
  cases Option.some.inj (a.source.file.selected.symm.trans selected)
  rw [num] at root
  have idEntry := Option.some.inj (root.symm.trans slot)
  have initial := a.source.file.file.openFilePresent
  rw [idEntry,description] at initial
  have initial := Option.some.inj initial.symm
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,opened,_,same,data,back,actual⟩ := core
  have cf := ReadRequest.frame a.caller a.buf
  have tab := (ReadFile.KernelFrame.kept cf).table.trans selected
  have sel := (Close.phase_table inc (inc.current.symm.trans cur)).trans ((tableAfter prior).trans tab)
  obtain ⟨_,stores,_⟩ := actual.writes ready.scratch (ReadFile.Across.of_dataAfter prior inc cur data back)
  have handoff {n} (offset : AtOffset out id (pos+n)) : AtOffset o.store id (pos+n) :=
    ((offset.phase back (data.current.trans cur)).kept stores).expired finalTimes
  have desc := opened.trans initial
  have entryEq := same.trans idEntry
  cases data with
  | error e =>
    have neg : ¬0<e.toErrno.result.toInt := by cases e <;> decide
    rw [ReadFile.Returned,ite_eq_right neg] at actual
    refine ⟨0,Nat.zero_le _,Nat.zero_le _,?_,handoff ?_⟩
    · rw [actual.2.2.2.1,Nat.zero_min]; rfl
    refine ⟨_,entry,sel,slot,?_⟩
    rw [←entryEq,file.file.openFilePresent,desc,Nat.add_zero]
  | copied n dst limit avail _ frame _ _ =>
    have position := congrArg OpenFile.offset desc
    change file.file.openFile.offset=pos at position
    have delivered : (word nominal.values 0).toNat=min n (word a.caller.args 2).toNat := by
      by_cases zero : n=0
      · subst n
        rw [ReadFile.Returned,ite_eq_right (by decide : ¬0<(BitVec.ofNat 64 0).toInt)] at actual
        rw [actual.2.2.2.1,Nat.zero_min]; rfl
      · exact ReadFile.positiveCount actual rfl (Nat.pos_of_ne_zero zero) limit a.source.small ready.input.positive
    refine ⟨n,limit,position ▸ avail,delivered,handoff ?_⟩
    obtain ⟨_,rfl⟩ := frame.eq
    refine ⟨_,entry,sel,slot,?_⟩
    simp [KernelData.setOpenFileOffset,OpenFileTable.insert,entryEq,desc]

end ProvableZdr.Llama2c.ReadCheckpoint.AtOffset
