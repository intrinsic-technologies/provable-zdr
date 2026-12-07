import ProvableZdr.Gate.Proof.Pid1Prov.ForkPendingSpan
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkCopyAt
import ProvableZdr.Gate.Proof.SegmentLayout
import ProvableZdr.Gate.Census.Prov.Facts
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Retry

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census.Prov Contracts.Reply

/-- A row supplied at the measured PID-1 fork instruction. -/
abbrev ForkWord (a v : Nat) : Prop := ∀ {h s w}, Invariant installed h s w →
  Control.selected s → s.RIP = 0x400214 → WordAt s a v

private theorem saved_word {a v h s w entry} (row : ForkWord a v)
    (nr : Engine.syscallNumber entry.context = 57) (ret : entry.returnPoint.rip = 0x400216)
    (inv : Invariant installed h s w) (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (saved : SavedEntry s entry) : WordAt s a v := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    obtain ⟨t,found,user⟩ := (boot_pid1_process loaded).2
    obtain ⟨u,hit,phase⟩ := saved
    cases Option.some.inj (hit.symm.trans found)
    rw [user] at phase
    rcases phase with eq | ⟨_,eq⟩ <;> contradiction
  | @snoc hist src d dst es _ step ih =>
    let e : Edge := ⟨src,d,dst,es⟩
    obtain ⟨v',archived⟩ := inv.prefix hist.length e (by simp [e])
    have before : Invariant installed hist src v' := by simpa using archived
    have gate : PriorTransfers hist := fun {pre x tail} split =>
      past (pre := pre) (post := tail ++ [e]) (by simp [split,e])
    have localMachine : ∀ x ∈ hist, MachineInv x.before := fun x member => machines x (List.mem_append_left _ member)
    by_cases prior : SavedEntry src entry
    · obtain ⟨cur,⟨t,found,phase⟩,zombies,_⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkPendingSpan
          ProvableZdr.Gate.Proof.Pid1Prov.savedForkSpan) nr ret before gate localMachine prior
      have passive (answers) : d ≠ .reply answers := by
        intro decision
        obtain ⟨call,pending,_,same⟩ := pendingSyscall?_of cur found phase
        obtain ⟨_,_,_,user,_⟩ := fork_reply_returns_user before pending (same ▸ nr) (decision ▸ step)
        obtain ⟨u,hit,tag⟩ := saved
        rw [hit, Option.map_some] at user
        rw [Option.some.inj user] at tag
        rcases tag with eq | ⟨_,eq⟩ <;> contradiction
      have view := ((privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward
        ProvableZdr.Gate.Proof.Launch.pending_nonreply_silent) cur found phase zombies passive step).1
      obtain ⟨bound,small,data⟩ := ih before gate localMachine prior
      refine ⟨bound,small,fun j hj => ?_⟩
      simpa only [Control.gateByte,KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing] using data j hj
    · have interval : EntryInterval (hist ++ [e]) entry hist e [] := ⟨rfl,step,prior,saved,by simp⟩
      obtain ⟨ip,record,back⟩ := interval.issuedSaved before (machines e (by simp [e]))
      obtain ⟨i,decision,on,loc⟩ := parentInstruction_source record
      have pc : src.RIP = 0x400214 := by
        have h := congrArg (fun x : BitVec 64 => x-2) (back.symm.trans ret)
        rw [BitVec.add_sub_cancel] at h
        exact loc.trans h
      change d = .run i at decision
      subst d
      obtain ⟨t,found,actual⟩ := launch_syscall_entry before on (Or.inl pc) i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans actual)
      obtain ⟨bound,small,data⟩ := row before on pc
      refine ⟨bound,small,fun j hj => ?_⟩
      let ent := Syscall.entryOf (attemptState src i.bits)
      have next : (Syscall.pending src pid1 t i.bits).external.task? pid1 = some {t with phase := .syscall ent} := by
        simp [Syscall.pending,ent,Syscall.entryOf,task?_setTask]
      have same : Control.gateByte (Syscall.pending src pid1 t i.bits) (a+j) = Control.gateByte src (a+j) := by
        simp only [Control.gateByte,next,found,Option.bind_eq_bind,Option.bind_some]
        rfl
      exact same.trans (data j hj)

theorem word_at_pending_fork {h s w a v} (row : ForkWord a v) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 57) : WordAt s a v := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have ret := (src.extra.pendingFork _ _ found phase nr).2.1
  exact saved_word row nr (BitVec.toNat_inj.mp ret) inv src.extra.transfers src.prefixMachine
    ⟨_,found,Or.inl phase⟩

private theorem copy_word {h s w u es answers tid args a v} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (above : 1 < tid.val) (word : WordAt s a v) (inside : ∀ i < 8, Pid1BssAddress (a+i)) :
    Extra.taskBytes u tid a (Extra.leBytes 8 v) := by
  intro i hi
  change i < 8 at hi
  rw [KernelFrame.fork_child_bss_byte_of_mapping inv src.machine src.extra.prefixRest.bssValid step seen above _ (inside i hi)]
  change Control.gateByte s (a+i) = _
  rw [word.2.2 i hi]
  simp only [Extra.leBytes,List.getElem_map,List.getElem_range,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

/-- Both pointers follow the actual fork into its newly allocated address space. -/
theorem fork_pointers {h s w u es answers tid args} (spill : ForkWord 0x447a98 0x44e008)
    (config : ForkWord 0x44e018 pathAddress) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (above : 1 < tid.val) :
    Extra.taskBytes u tid 0x447a98 (Extra.leBytes 8 0x44e008) ∧
      Extra.taskBytes u tid 0x44e018 (Extra.leBytes 8 pathAddress) :=
  ⟨copy_word inv src step seen above (word_at_pending_fork spill inv src call nr) (by intro; intro; constructor <;> omega),
   copy_word inv src step seen above (word_at_pending_fork config inv src call nr) (by intro; intro; constructor <;> omega)⟩

/-- Fork duplicates every readable byte of the gate's read-only load segment. -/
theorem fork_rodata_byte {h s w u es answers tid args off} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (above : 1 < tid.val) (bound : off < 0x318) :
    Extra.taskByte u tid (0x407000+off) = some (Qemu.image.byte (0x2a000+off)) := by
  obtain ⟨parent,sp,born,present,vm,after_,childSpace,store⟩ := KernelFrame.fork_storage inv src.machine step seen above
  have valid := src.extra.prefixRest.bssValid
  have space : s.external.space? ⟨0⟩ = some sp := valid.pid1Space parent present ▸ vm
  let seg : Loader.LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩
  have mem : seg ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨actual,m,p,atSp,atM,back,_,low,read⟩ := inv.endpoint.refined.machine.images.segment mem (off := off) bound
  cases Option.some.inj (atSp.symm.trans space)
  have copied := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkCopyAt
    ProvableZdr.Gate.Proof.KernelFrame.fork_read) valid space atM back low
  have user : AddressSpace.isUserAddress (0x407000+off) = true := by
    exact (by decide +kernel : ∀ i : Fin 0x318, AddressSpace.isUserAddress (0x407000+i.val) = true) ⟨off,bound⟩
  simpa only [Extra.taskByte,after_,childSpace,store,user,↓reduceIte,bind,Option.bind] using
    copied.trans (read (by decide) bound)

/-- Read the literal in the child's duplicated read-only PT_LOAD. -/
theorem fork_literal {h s w u es answers tid args} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (above : 1 < tid.val) : Extra.taskBytes u tid pathAddress (pathBytes ++ [0]) := by
  intro i hi
  change i < 8 at hi
  have copied := fork_rodata_byte (off := 0x105+i) inv src step seen above (by omega)
  have value : ∀ j : Fin 8, Qemu.image.byte (0x2a000+(0x105+j.val)) = (pathBytes ++ [0])[j.val] := by decide +kernel
  simpa only [← Nat.add_assoc] using copied.trans (congrArg some (value ⟨i,hi⟩))

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
