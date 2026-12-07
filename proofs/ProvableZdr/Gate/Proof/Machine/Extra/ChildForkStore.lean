import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkMemory
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackTrap
import X86Proofs.Program.ImageSections

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs

/-- Every byte in the measured gate executable text precedes the BSS,
and its page is disjoint from every BSS page. -/
private theorem text_page {x : BitVec 64 × UInt8} (mem : x ∈ Img.image.code) {a : Nat} (inside : Pid1BssAddress a) :
    x.1.toNat / BackingStore.pageSize ≠ a / BackingStore.pageSize := by
  have inText : x ∈ Img.textSection.toCodeMap := by
    change x ∈ Img.sections.toCodeMap at mem
    simpa only [Img.sections,Prelude.ImageSections.toCodeMap,List.flatMap_cons,List.flatMap_nil,List.append_nil] using mem
  have upper := (Prelude.ImageSection.contains_of_mem_toCodeMap (s := Img.textSection) (by decide +kernel) inText).2
  change x.1.toNat < 0x40698f at upper
  have low := inside.1
  change x.1.toNat / 4096 ≠ a / 4096
  omega

/-- A write to any private BSS byte of the selected child preserves its
whole measured text, even for a text byte at the same page offset. The
duplicated page's uniqueness separates the two physical backing locations. -/
theorem ForkMemory.store {s u : KernelState} {tid a val} (mem : ForkMemory s tid)
    (ref : KernelData.UserExecution s.external tid) (inside : Pid1BssAddress a)
    (write : u.external = Machine.Platform.writeByte s.external a val) : ForkMemory u tid := by
  have was := TaskAt.lookup ref.toTaskAt
  obtain ⟨⟨sp,vm,text⟩,bss⟩ := mem ref.task was
  obtain ⟨sp',mapped,p,vm',atPage,back,kind,writable,unique⟩ := bss a inside
  cases Option.some.inj (vm.symm.trans vm')
  have current := VM.memory_space_of ref.selected was vm
  have slot : LinuxUserProofs.Memory.location sp a = some (p,a % BackingStore.pageSize) := by
    simp [LinuxUserProofs.Memory.location,AddressSpace.resolve,atPage,back]
  rw [LinuxUserProofs.Memory.writeByte_eq] at write
  intro task hit
  have prior : s.external.task? tid = some task := by rw [write] at hit; exact hit
  cases Option.some.inj (was.symm.trans prior)
  refine ⟨⟨sp,by rw [write]; exact vm,?_⟩,?_⟩
  · intro x member
    obtain ⟨low,m,found,execute,byte⟩ := text x member
    refine ⟨low,m,found,execute,?_⟩
    rw [write]
    change LinuxUserProofs.Memory.byte sp (LinuxUserProofs.Memory.writeByte (LinuxUserProofs.Memory.space s.external) s.external.backing a val) x.1.toNat = x.2
    rw [current]
    refine (LinuxUserProofs.Memory.byte_writeByte_of_separate sp sp s.external.backing a val _ ?_).trans byte
    intro place loc textLoc
    cases Option.some.inj (loc.symm.trans slot)
    exact unique _ (text_page member inside) (VM.location_backing_page textLoc)
  · intro addr range
    obtain ⟨v,m,p,found,rest⟩ := bss addr range
    exact ⟨v,m,p,by rw [write]; exact found,rest⟩

/-- A multi-byte store is an ordered fold of byte writes. Each write still
uses the same selected task and address space. -/
theorem ForkMemory.word {s u : KernelState} {tid addr n} {value : BitVec n}
    (mem : ForkMemory s tid) (ref : KernelData.UserExecution s.external tid)
    (inside : ∀ j < n / 8, Pid1BssAddress ((addr + BitVec.ofNat 64 j).toNat))
    (store : u.external = X86Proofs.memStore s.external addr value) : ForkMemory u tid := by
  let put (k : KernelData) (j : Nat) :=
    Machine.Platform.writeByte k (addr + BitVec.ofNat 64 j).toNat (UInt8.ofNat (value.toNat >>> (8*j)))
  have fold (js : List Nat) (k : KernelData) (bounds : ∀ j ∈ js, j < n / 8)
      (before : ForkMemory {s with external := k} tid) (owner : KernelData.UserExecution k tid) :
      ForkMemory {s with external := js.foldl put k} tid := by
    induction js generalizing k with
    | nil => exact before
    | cons j js ih =>
      have one : ForkMemory {s with external := put k j} tid :=
        before.store owner (inside j (bounds _ List.mem_cons_self)) rfl
      have actor : KernelData.UserExecution (put k j) tid := by
        dsimp only [put]
        rw [LinuxUserProofs.Memory.writeByte_eq]
        exact ⟨⟨owner.present⟩,owner.selected,owner.user,owner.spacePresent⟩
      exact ih _ (fun x member => bounds x (List.mem_cons_of_mem _ member)) one actor
  have result := fold (List.range (n / 8)) s.external (fun _ => List.mem_range.mp) mem ref
  have frame : u.external = (List.range (n / 8)).foldl put s.external := store
  change ForkMemory {s with external := u.external} tid
  rw [frame]
  exact result

/-- At each of the three dup2 CALL sites, the dispatcher stack determines
the eight physical bytes of the pushed continuation. These bytes belong to
the child's duplicated BSS and the store preserves its measured executable. -/
theorem ForkMemory.dup_call {s : KernelState} {tid p j} (memory : ForkMemory s tid) (site : DupCall)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = site.pc)
    (stack : stackPtr s = 0x4479d0) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x400180 ∧ stackPtr u = 0x4479c8 ∧
      ForkMemory u tid ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  have slot : pushAddr s = 0x4479c8 := by rw [pushAddr,stack]; decide
  have image := (memory ref.task (TaskAt.lookup ref.toTaskAt)).1
  have inside : ∀ j : Fin 8, Pid1BssAddress (0x4479c8 + j.val) := by decide +kernel
  have bytes : ∀ j : Fin 8, Pid1BssAddress (((0x4479c8 : BitVec 64) + BitVec.ofNat 64 j.val).toNat) := by
    decide +kernel
  obtain ⟨u,ran,rip,sp,wrote,next,row⟩ := dup_call_step site held ref (user_execution_lookup ref)
    image i ready pc (by rw [slot]; decide) (memory.access ref _ (.inr rfl) (by rw [slot]; exact fun n lt => inside ⟨n,lt⟩))
  exact ⟨u,ran,rip,sp.trans slot,memory.word ref (by rw [slot]; exact fun n lt => bytes ⟨n,lt⟩) wrote,next,row⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
