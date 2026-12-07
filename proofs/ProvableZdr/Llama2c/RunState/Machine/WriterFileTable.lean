import ProvableZdr.Llama2c.RunState.Machine.WriterGlobals
import ProvableZdr.Llama2c.Main.Exit.FatalFileTable

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Musl.Stdio Llama2c.Calls Mallocng Llama2c.Main

theorem MessageStore.selected {c m} (frame : MessageStore c m) : ∃ sp, m.currentSpace?=some sp := by
  cases found : m.currentSpace? with
  | some sp => exact ⟨sp,rfl⟩
  | none =>
    obtain ⟨mapping,hit,_⟩ := frame.file.readable.2 0 (by decide)
    simp [Memory.space,found,AddressSpace.mappingAt?,AddressSpace.mapping?] at hit

/-- On the message path the heap FILE list is empty. The only FILE changed by
    fwrite is stderr, whose callback returned with its pending byte count zero. -/
theorem MessageStore.exitFiles {c m l s J} (frame : MessageStore c m) (input : MessageInput l s J c) :
    Exit.ExitFileTable [] m := by
  have read {a n} (rd : Readable c.mem a n) : Readable m a n :=
    ⟨rd.1,Accessible.of_space' frame.space rd.2⟩
  have stdIn := input.files.staticIn.ofFields frame.space (frame.otherField (.inl rfl))
  have stdOut := input.files.staticOut.ofFields frame.space (frame.otherField (.inr rfl))
  have table : ∀ p, Musl.Stdio.Exit.Represented [] p → ∃ kind, FileRep m p kind := by
    rintro p (rfl|rfl|rfl|⟨f,h,rfl⟩)
    · exact ⟨_,stdIn⟩
    · exact ⟨_,stdOut⟩
    · exact ⟨_,frame.file⟩
    · exact False.elim (List.not_mem_nil h)
  have inj := input.stack.injective.of_space frame.space
  refine ⟨.inl rfl,read input.files.listHead.1,?_,?_,?_,?_,frame.file,table,?_⟩
  · exact Musl.Stdio.Exit.writableOfSpace frame.space input.files.listHead.2
  · exact (frame.load 0x4177c0 64 (by decide) (.inr (by decide)) (.inl (by decide))).trans input.files.noFiles
  · intro r member
    simp only [Musl.Stdio.Exit.refs,List.mem_cons,List.not_mem_nil,or_false] at member
    have old := input.files.references r (by rcases member with rfl|rfl|rfl <;> decide)
    refine ⟨read old.1,Eq.trans ?_ old.2⟩
    rcases member with rfl|rfl|rfl <;> exact frame.load _ _ (by decide) (by first | exact .inl (by decide) | exact .inr (by decide)) (.inl (by decide))
  · exact ⟨read input.files.locks.1,
      (frame.load 0x417363 8 (by decide) (.inr (by decide)) (.inl (by decide))).trans input.files.locks.2⟩
  · intro p hp; obtain ⟨kind,file⟩ := table p hp
    refine ⟨⟨file.readable,file.writable,fun x y _ _ => inj x y trivial trivial⟩,?_⟩
    rcases hp with rfl|rfl|rfl|⟨f,h,rfl⟩
    · exact ⟨stdIn.noPendingWrite (by decide) (by decide),
        (frame.otherField (.inl rfl) 8 64 (by decide)).trans
          (input.pristine.empty.trans (frame.otherField (.inl rfl) 16 64 (by decide)).symm)⟩
    · refine ⟨?_,stdOut.noPendingRead (.inl rfl)⟩
      have sum := input.pristine.output
      have zero : stdoutPending {s with external:=c.mem}=0 := by omega
      change (field c.mem stdout 40 64).toNat-(field c.mem stdout 56 64).toNat=0 at zero
      change field m stdout 40 64=field m stdout 56 64
      rw [frame.otherField (.inr rfl) 40 64 (by decide),frame.otherField (.inr rfl) 56 64 (by decide)]
      have bounds := input.files.staticOut.writeBounds
      change WriteBounds _ (field c.mem stdout 56 64) (field c.mem stdout 40 64) _ _ at bounds
      rcases bounds with ⟨lo,hi,_⟩|⟨_,ordered,_,_⟩
      · exact hi.trans lo.symm
      · apply BitVec.eq_of_toNat_eq
        have le := BitVec.le_def.mp ordered
        omega
    · exact ⟨(Llama2c.ReadCheckpoint.stderrBounds frame.file).1,frame.file.noPendingRead (.inr rfl)⟩
    · exact False.elim (List.not_mem_nil h)

end ProvableZdr.Llama2c.RunState.Machine
