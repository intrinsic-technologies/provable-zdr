import ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations.Room
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekReply

namespace ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Img Musl.Stdio Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations

open Img Llama2c.ReadCheckpoint.CheckpointClosure Musl.Stdio.Interior Composition.CallLegs
open Mallocng.ScratchDepth.Interior
private theorem withBacking {k m} (hist : TimersExpired k m) (b : BackingStore) :
    TimersExpired {k with backing := b} {m with backing := b} := by
  induction hist with
  | refl => exact .refl _
  | expire time found target armed _ ih => exact .expire time found target armed ih

private theorem pathOk {s : KernelState} {sp p} (selected : s.external.currentSpace?=some sp)
    (h : PathBytes sp s.external.backing p false) : Spec.Llama2c.OpenPathOk s p := by
  have valid (i : Nat) (hi : i<8) : AddressSpace.isUserAddress (p.toNat+i)=true := by
    apply decide_eq_true; have := h.low; omega
  have zero := valid 0 (by decide)
  simp only [Nat.add_zero] at zero
  have two : AddressSpace.isUserAddress (p.toNat+1+1)=true := valid 2 (by decide)
  refine ⟨sp,selected,Or.inl ?_⟩
  rw [AddressSpace.readPrefix,ite_eq_right (by simp [zero]),h.slash,
    AddressSpace.readPrefix,ite_eq_right (by simp [valid 1 (by decide)]),h.name,AddressSpace.readPrefix]
  simp only [two,Bool.not_true,Bool.false_eq_true,↓reduceIte,h.nul,AddressSpace.readPrefix]
  decide +kernel


def Packet (l : Launch) (c : Regs × KernelData) (r : KernelState × Decision) : Prop :=
  ∃ value dst, Musl.CallReplied r.1 r.2 Open.number (· = Musl.openArguments c.1) value dst ∧
    OpenEntry.Returned r.1.external false l.ports.model l.ports.tokenizer value dst ∧
    Spec.Llama2c.OpenPathOk r.1 (word c.1 7)

theorem classify {l : Launch} {c : Regs × KernelData} {v m o rs}
    (pre : openSpec.pre c v m) (post : (Musl.openSpec image.code).post c o rs)
    (room : OpenEntry.KernelRoom c.2 (word c.1 7) false)
    (fs : c.2.fileSystem = l.initial.external.fileSystem) (flags : word c.1 6 = 0)
    (apart : Apart c.2 (word c.1 7) 8 (Musl.wrapperFrame c.1 Musl.openDepth).1 Musl.openDepth)
    {r} (member : r ∈ rs) : Packet l c r := by
  obtain ⟨rfl, rfl, -, -, readyKept⟩ := pre
  obtain ⟨t, s, d, value, k', cur, before, call, rest⟩ := post.1
  obtain ⟨task, phase, k, found, hist, hs⟩ := before.1
  have loads := before.2
  let b := s.external.backing
  let k₀ : KernelData := {c.2 with backing := b}
  have sp₀ : (c.2.setTask t {task with phase}).currentSpace? = c.2.currentSpace? :=
    currentSpace_setTask_of_found _ t task _ found rfl
  have spS : s.external.currentSpace? = c.2.currentSpace? := by rw [hs]; exact hist.memory.1.trans sp₀
  have kept : Musl.KeptApart c.2 k₀ [Musl.wrapperFrame c.1 Musl.openDepth] := by
    refine ⟨⟨b, rfl⟩, fun a low ap => ?_⟩
    rw [Musl.memLoad_of_memory (b := k₀) (a := s.external) spS.symm rfl]
    exact loads a low ap
  have ready₀ := readyKept k₀ kept
  have ready : Musl.OpenReady s.external (Musl.openArguments c.1) := by
    have h := openReady_setTask (k := k₀) cur found phase ready₀
    have H := (Musl.openReadyKept (Musl.openArguments c.1)).along (withBacking hist b) h
    rw [hs]; exact H
  -- The path bytes at the syscall's backing.
  have path := room.path
  have low := path.low
  have load : memLoad s.external (word c.1 7) 64 = memLoad c.2 (word c.1 7) 64 :=
    loads _ (by unfold AddressSpace.userAddressLimit at low; unfold Memory.userLimit; omega)
      (fun w hw => List.mem_singleton.mp hw ▸ apart)
  have spaceS : Memory.space s.external = room.space := by simp only [Memory.space, spS, room.selected, Option.getD_some]
  have spaceC : Memory.space c.2 = room.space := by simp only [Memory.space, room.selected, Option.getD_some]
  have bytes := (PathBytes.ofWord path).ofLoad spaceC spaceS load
  have flagsRO : (Musl.openArguments c.1).arg2 = Spec.Llama2c.openFlagsRO := by
    change BitVec.signExtend 64 ((c.1[6].get 64).setWidth 32 ||| OpenFlags.O_LARGEFILE) = _
    have f : c.1[6].get 64 = 0 := flags
    rw [f]; decide
  have rel := PathBytes.checkpointRelease l s.external (by rw [hs]; exact (expiredFileFrame hist).1.trans fs) (by rw [hs]; change k.hostFacts.fileIdentitiesMapped = _; rw [(expiredFileFrame hist).2.1]; exact room.mapped)
    (Musl.openArguments c.1) flagsRO (fun sp sel => by
      obtain rfl := Option.some.inj (sel.symm.trans (spS.trans room.selected)); exact bytes)
  have nk : NoKvm s.external := by rw [hs]; have nk := expiredNoKvm hist (show NoKvm (c.2.setTask t {task with phase}) from ⟨room.noKvm.files,room.noKvm.vms⟩); exact ⟨nk.files,nk.vms⟩
  have packet := call
  obtain ⟨a, rfl, -, answers, -, ran⟩ := call
  rcases OpenLookup.every (OpenLookup.Ready.ofRegistry ready) rel nk answers profileCpu with ⟨e, bad⟩ | ⟨value', dst, reply, ran'⟩
  · rw [ran] at bad; cases bad
  rw [ran] at ran'
  cases ran'
  have ct : c.2.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
  have ct' : (c.2.setTask t {task with phase}).currentTask? = some {task with phase} := by
    simp [KernelData.currentTask?, cur, task?_setTask]
  have tbl : (c.2.setTask t {task with phase}).currentFileTable? = c.2.currentFileTable? := by
    simp only [KernelData.currentFileTable?, ct, ct']; rfl
  have avail : OpenLookup.Available s.external 3 := by
    rw [hs]; exact fun tab found' => room.available tab (tbl.symm.trans ((expiredSelection hist).1.symm.trans found'))
  have ret := OpenLookup.descriptors reply avail
  rcases rest with ⟨cl, -⟩ | ⟨-, hrs, wr⟩
  · have f : c.1[6].get 64 = 0 := flags
    have := cl.1
    simp only [Musl.openFlags, f] at this
    exact absurd this (by decide)
  rw [hrs] at member
  cases List.mem_singleton.mp member
  have now := spS.trans room.selected
  exact ⟨_, _, packet, ret, pathOk now bytes⟩

theorem installNoKvm {k : KernelData} {task : Task} {inode : FileId} (ok : NoKvm k) :
    NoKvm (k.installOpenFile task.fileTable 3 (OpenLookup.releaseFile inode) false) := by
  refine ⟨?_, ok.vms⟩
  intro id description found obj
  change (k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile inode)).get? id = some description at found
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; intro eq; cases eq
  · exact ok.files id description found obj

end ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations
