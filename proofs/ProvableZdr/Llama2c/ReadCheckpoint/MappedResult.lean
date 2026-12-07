import ProvableZdr.Llama2c.ReadCheckpoint.MappedHeap
import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open Musl.Mman Mmap.MmapFile Mmap

/-- The mapper receives the kernel's actual candidate address. At the wrapper
    return every old mapping is intact and the whole checkpoint is readable. -/
theorem mmapResultWith {a : Activation} {o rs} {timer : Prop} (r : ReadyWith a timer) (post : fileSpec.post a o rs) :
    MapsOn a.caller.mem o.store (fun x => (Memory.space a.caller.mem).mappingAt? x≠none) ∧
    (word o.values 0≠ -1 → Placement (Memory.space a.caller.mem) (word o.values 0) ∧
      Readable o.store (word o.values 0) Spec.Llama2c.ckptLen ∧
      ∀ i<Spec.Llama2c.ckptLen, ∃ mp pg,
        (Memory.space o.store).mappingAt? ((word o.values 0).toNat+i)=some mp ∧
        mp.backing=some pg ∧ a.src.pages.get? (i/BackingStore.pageSize)=some pg) := by
  obtain ⟨_,s,_,_,_,cur,_,before,_,effect,_,rax,_,after_,_⟩ := post
  obtain ⟨t,sp,ct,sel,d,choice,file,rfl,rfl⟩ := effect
  have entry := before.space (fun _ => rfl)
  have actual : Memory.space s.external=sp := by simp only [Memory.space,sel,Option.getD_some]
  have input := entry.symm.trans actual
  have found : s.external.space? t.space=some sp := by
    simpa only [KernelData.currentSpace?,ct,Option.bind_some] using sel
  have valid := r.valid sp ((before.currentSpace cur).symm.trans sel)
  have frame := chosen_frame d ct found valid
    (fun x mp pg hm hp => file ▸ r.fresh x mp pg (input ▸ hm) hp) choice
  have output := after_.space (fun _ => rfl)
  constructor
  · intro x hx
    exact (congrArg (fun sp : AddressSpace => sp.mappingAt? x) output).trans
      ((frame.mappings _ (Option.ne_none_iff_exists'.mp (input ▸ hx))).trans
        (congrArg (fun sp : AddressSpace => sp.mappingAt? x) entry))
  intro ok
  let raw := (chosenEffect s.external t.space d.file.file choice).value
  have good : ¬Musl.ErrorResult (mmapFix a.caller.args raw) := fun err => ok (rax.trans (ite_eq_left err))
  have fixed : mmapFix a.caller.args raw=raw := by
    unfold mmapFix at good ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at good
      exact (good (by decide)).elim
    · rfl
  have base : word o.values 0=raw := rax.trans ((ite_eq_right good).trans fixed)
  rw [fixed] at good
  obtain ⟨_,_,k,_,elapsed,pre⟩ := before.1
  have orig : s.external.fileSystem.contents.get? d.file.file=some (.known Spec.Llama2c.ckptLen a.src.pages) := by
    rw [file,pre]
    change k.fileSystem.contents.get? a.src.file.file = _
    rw [(Musl.Stdio.expiredFileFrame elapsed).1]; exact a.src.contents
  have pages : d.pages=a.src.pages := by
    injection d.contents.symm.trans orig with eq
    injection eq
  cases choice with
  | failed e => exact (good (Musl.errorResult_result e)).elim
  | failedAfterUnmap _ replaces => exact ((by decide : fileArgs.replaces≠true) replaces).elim
  | allocated addr =>
    obtain ⟨place,addrEq⟩ := placementOfCandidate addr.property
    change word o.values 0=BitVec.ofNat 64 addr.val at base
    obtain ⟨read,bytes⟩ := installedBytes (fd:=3) ct found valid place d.contents d.dense
    unfold installed at read bytes
    rw [addrEq] at read bytes
    rw [base]
    refine ⟨by rw [input]; exact place,⟨read.1,?_⟩,?_⟩
    · intro i hi
      obtain ⟨mp,hit,perm⟩ := read.2 i hi
      exact ⟨mp,by rw [output]; exact hit,perm⟩
    · intro i hi
      obtain ⟨mp,pg,hit,back,page⟩ := bytes i hi
      exact ⟨mp,pg,by rw [output,addrEq]; exact hit,back,by rw [←pages]; exact page⟩

theorem mmapResult {a : Activation} {o rs} (r : FileReady a) (post : fileSpec.post a o rs) :
    MapsOn a.caller.mem o.store (fun x => (Memory.space a.caller.mem).mappingAt? x≠none) ∧
    (word o.values 0≠ -1 → Placement (Memory.space a.caller.mem) (word o.values 0) ∧
      Readable o.store (word o.values 0) Spec.Llama2c.ckptLen ∧
      ∀ i<Spec.Llama2c.ckptLen, ∃ mp pg,
        (Memory.space o.store).mappingAt? ((word o.values 0).toNat+i)=some mp ∧
        mp.backing=some pg ∧ a.src.pages.get? (i/BackingStore.pageSize)=some pg) := mmapResultWith r post

end ProvableZdr.Llama2c.ReadCheckpoint
