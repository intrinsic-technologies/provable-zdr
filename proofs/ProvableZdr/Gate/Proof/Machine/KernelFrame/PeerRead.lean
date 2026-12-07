import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerBytes
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

private def ReadPass (pb : Nat) (k u : KernelData) : Prop :=
  ∀ tid, tid ≠ pid1 → k.current = some tid → PageAlloc k → IsolatedPage k pb →
    u.current = some tid ∧ PageAlloc u ∧ IsolatedPage u pb ∧
    ∀ off < BackingStore.pageSize, u.backing.read pb off = k.backing.read pb off

private theorem ReadPass.trans {pb k v u} (a : ReadPass pb k v) (b : ReadPass pb v u) : ReadPass pb k u := by
  intro t off sel alloc iso
  obtain ⟨cur, alloc', iso', read⟩ := a t off sel alloc iso
  obtain ⟨last, alloc'', iso'', lastRead⟩ := b t off cur alloc' iso'
  exact ⟨last, alloc'', iso'', fun n hn => (lastRead n hn).trans (read n hn)⟩

private theorem ReadPass.of_step {pb k u} (frame : PageStep k u) (current : u.current = k.current)
    (read : pb < k.backing.nextPage → ∀ off < BackingStore.pageSize,
      u.backing.read pb off = k.backing.read pb off) : ReadPass pb k u := by
  intro _ _ sel alloc safe
  have pf := frame alloc
  exact ⟨current.trans sel,alloc.step pf,safe.of_pageFrame pf,read safe.2.1⟩

private theorem read_attempt (pb : Nat) {s u : KernelState} {tid} (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) : ReadPass pb s.external u.external := by
  apply Files.attempt_relation (ReadPass pb) ReadPass.trans _ _ _ i task ran
  · intro s u stamp fault step
    intro t off selected alloc safe
    have gen := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s u stamp fault step
    have rows := PageStep.generated ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s u stamp fault step alloc
    have current : u.external.current = s.external.current := by
      obtain ⟨_, eq | ⟨_,_,_,_,_,_,eq⟩⟩ := gen.changes <;> rw [eq] <;> rfl
    refine ⟨current.trans selected,alloc.step rows,safe.of_pageFrame rows,?_⟩
    apply (GeneratedOmit.generated_omit_page s u stamp fault pb _ step).page
    intro sp found
    unfold KernelData.currentSpace? KernelData.currentTask? at found
    rw [selected,Option.bind_some] at found
    obtain ⟨t',row,space⟩ := Option.bind_eq_some_iff.mp found
    exact (safe.1.peer t t' off row).2 sp space
  · intro k u tid trap fixed
    apply ReadPass.of_step (PageStep.repairWrite fixed)
    all_goals
      unfold Attempt.repairWrite? at fixed
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at fixed
      obtain ⟨_,_,task,_,_,_,_,_,mid,copy,rfl⟩ := fixed
    · unfold KernelData.copyFilePage at copy
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
      obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
      rfl
    · exact fun low _ hoff => BssStep.copyFilePage_read_below (u := mid) copy low hoff
  · intro k u tid trap fails grow
    apply ReadPass.of_step (PageStep.growStack parentGrowth grow)
    all_goals obtain ⟨_,_,task,start,count,perm,kind,_,_,rfl⟩ := growStack?_eq_some grow
    · unfold StackGrowth.grow; split <;> rfl
    · exact fun low off hoff => VM.stackGrowth_read_below k task.space start count pb off perm kind low hoff

private theorem selected_peer {s u : KernelState} {i es} (idle : ¬Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ tid, ∃ t : KernelData.UserExecution s.external tid, tid ≠ pid1 ∧ s.external.userExecution? tid = some t := by
  cases sel : s.external.current with
  | none => simp [Engine.step,sel] at step
  | some tid =>
    cases found : s.external.userExecution? tid with
    | none => simp [Engine.step,sel,found] at step
    | some t =>
      refine ⟨tid,t,fun eq => ?_,found⟩
      subst tid
      exact idle ⟨sel, by simp only [TaskAt.lookup t.toTaskAt,Option.any_some]; exact t.user⟩

/-- The bytes of an isolated parent page survive every generated pass, stack retry, and
fatal-trap decision of a peer instruction. -/
theorem peer_run_read_page {s u : KernelState} {i es pb} (mi : MachineInv s) (idle : ¬Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (safe : IsolatedPage s.external pb) :
    ∀ off < BackingStore.pageSize, u.external.backing.read pb off = s.external.backing.read pb off := by
  obtain ⟨tid,t,off,_⟩ := selected_peer idle step
  have got := Files.run_relation_or_trapped (ReadPass pb) (read_attempt pb) (fun caller entry prev =>
    prev.trans (ReadPass.of_step (.setTask _ _ _ (TaskAt.lookup caller.toTaskAt) rfl) rfl (fun _ _ _ => rfl))) step
  rcases got with h | ⟨_,task,mid,trap,ref,_,_,ran,_,h,fatal⟩
  · exact (h tid off t.selected mi.peerPages.2 safe).2.2.2
  · obtain ⟨p,signal,_,_,rfl⟩ := accepted_trap_groupExit mi task ran ref fatal
    have stored := Stored.groupExit mid.external ref.task.process p (.killed signal true) (mid.external.threadsInOrder ref.task.process)
    rw [stored.backing]
    exact (h tid off t.selected mi.peerPages.2 safe).2.2.2

/-- A peer instruction and each of its retries leave the parent's address space intact. -/
theorem peer_run_parent_space {s u i es} (mi : MachineInv s) (idle : ¬Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) : u.external.space? ⟨0⟩ = s.external.space? ⟨0⟩ := by
  obtain ⟨tid,t,other,active⟩ := selected_peer idle step
  have nz := (mi.peerPages.2.peers tid t.task other (TaskAt.lookup t.toTaskAt)).1
  exact parentSpace_childRun P t nz i (fun _ _ => {}) (generatedPassFrame_of_platform ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i) active (by
    intro v trap ref ran ended
    obtain ⟨p,sig,_,_,rfl⟩ := accepted_trap_groupExit mi t ran ref ended
    simp only [KernelData.space?,(Stored.groupExit ..).spaces]) step

/-- For a peer run, every readable mapping with an isolated backing keeps its parent byte,
including writable mappings on the initial stack and outside the gate BSS. -/
theorem peer_run_mapped_byte {h s w u i es sp addr m pb} (inv : Invariant installed h s w)
    (mi : MachineInv s) (idle : ¬Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (vm : s.external.space? ⟨0⟩ = some sp) (mapped : sp.mappingAt? addr = some m)
    (back : m.backing = some pb) (safe : IsolatedPage s.external pb) :
    Control.gateByte u addr = Control.gateByte s addr := by
  have unchanged := peer_run_parent_space mi idle step
  obtain ⟨parent,here,_,_,_⟩ := mi.pid1.pid1Process.task
  have sid := inv.endpoint.refined.machine.images.taskSpace _ here
  have sel := (BssStep.run_peer idle mi.pid1.pid1Process mi.defaultActions step mi.peerPages.2).pid1Space
  rw [here,Option.map_some,sid] at sel
  obtain ⟨next,now,nextSpace⟩ := Option.map_eq_some_iff.mp sel
  have same := peer_run_read_page mi idle step safe (addr % BackingStore.pageSize) (Nat.mod_lt _ (by decide))
  simp only [Control.gateByte, here, now, sid, nextSpace, unchanged, vm, bind, Option.bind,
    AddressSpace.readByte?, AddressSpace.resolve, mapped, back, Option.map_some, same]

theorem isolated_of_writable {h s w sp addr m pb} (inv : Invariant installed h s w) (mi : MachineInv s)
    (vm : s.external.space? ⟨0⟩ = some sp) (mapped : sp.mappingAt? addr = some m)
    (back : m.backing = some pb) (write : m.permissions.write = true) : IsolatedPage s.external pb := by
  have priv := inv.endpoint.refined.machine.privateWrites
  obtain ⟨peers,low⟩ := mi.peerPages.1 sp addr m pb vm mapped (priv.anonymous sp vm _ _ mapped write) write back
  exact ⟨peers, low, priv.disjoint sp vm _ _ _ mapped write back⟩

theorem peer_run_writable_byte {h s w u i es sp addr m pb} (inv : Invariant installed h s w)
    (mi : MachineInv s) (idle : ¬Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (vm : s.external.space? ⟨0⟩ = some sp) (mapped : sp.mappingAt? addr = some m)
    (back : m.backing = some pb) (write : m.permissions.write = true) :
    Control.gateByte u addr = Control.gateByte s addr :=
  peer_run_mapped_byte inv mi idle step vm mapped back (isolated_of_writable inv mi vm mapped back write)

theorem readable_mapping {h s w addr b} (inv : Invariant installed h s w) (mi : MachineInv s)
    (read : Control.gateByte s addr = some b) : ∃ sp m pb,
    s.external.space? ⟨0⟩ = some sp ∧ sp.mappingAt? addr = some m ∧ m.backing = some pb := by
  obtain ⟨parent, row, _, _, _⟩ := mi.pid1.pid1Process.task
  have sid := inv.endpoint.refined.machine.images.taskSpace _ row
  cases vm : s.external.space? ⟨0⟩ with
  | none => simp [Control.gateByte, row, sid, vm] at read
  | some sp =>
    cases mapped : sp.mappingAt? addr with
    | none => simp [Control.gateByte, row, sid, vm, AddressSpace.readByte?, AddressSpace.resolve, mapped] at read
    | some m =>
      cases back : m.backing with
      | none => simp [Control.gateByte, row, sid, vm, AddressSpace.readByte?, AddressSpace.resolve, mapped, back] at read
      | some pb => exact ⟨sp, m, pb, rfl, mapped, back⟩

/-- A readable source byte on a peer instruction only needs a separate isolation witness when
the parent mapping is read-only. Writable pages already have one in the source invariant. -/
theorem peer_run_readable_byte {h s w u i es addr b} (inv : Invariant installed h s w)
    (mi : MachineInv s) (idle : ¬Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (read : Control.gateByte s addr = some b)
    (readonly : ∀ sp m pb, s.external.space? ⟨0⟩ = some sp → sp.mappingAt? addr = some m →
      m.backing = some pb → m.permissions.write = false → IsolatedPage s.external pb) :
    Control.gateByte u addr = some b := by
  obtain ⟨sp, m, pb, vm, mapped, back⟩ := readable_mapping inv mi read
  cases perm : m.permissions.write with
  | true => exact (peer_run_writable_byte inv mi idle step vm mapped back perm).trans read
  | false => exact (peer_run_mapped_byte inv mi idle step vm mapped back (readonly sp m pb vm mapped back perm)).trans read

end ProvableZdr.Gate.Proof.KernelFrame
