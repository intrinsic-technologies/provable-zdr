import ProvableZdr.Mallocng.SyscallRecords
import ProvableZdr.Mallocng.ScratchDepth.Interior.InvocationBound

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Img

/-- The invocation's reply history contains the actual accepted decision and
    the physical pending state at which its raw arguments were read. -/
theorem WalkState.acceptedReplyRule {i x y answers} (state : WalkState i x)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next y []) :
    HeapReply i.selected (x.machine,.reply answers) ∧ i.rule (x.machine,.reply answers) := by
  cases state with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨task,found,user⟩ := run.user
    rw [vm_reject (engine_reply_user answers run.current found user)] at go
    contradiction
  | @pending n acc args F f site cont stack P regs k facts keeps call each tail held callers =>
    rcases (each _ _ _ call).every answers with rejected | ⟨z,t,step,run,only,_⟩
    · rw [go] at rejected; contradiction
    rw [go] at step; cases step
    exact heapReplyRule_of_prefix i.trace i.noExit (tail _ _ _ answers y t call go run)
      (call.agrees.reply go) run only (List.mem_append_right acc (List.mem_cons_self ..))

theorem WalkState.acceptedReply {i x y answers} (state : WalkState i x)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next y []) :
    HeapReply i.selected (x.machine,.reply answers) :=
  (state.acceptedReplyRule go).1

theorem protectPage_of_reply {s answers c selected}
    (reply : HeapReply selected (s,.reply answers))
    (record : Ladder.completedSyscall Spec.P s answers = some c) (protect : c.number = Spec.Llama2c.SYS_mprotect) :
    HeapProtectPage s.external c.arguments := by
  obtain ⟨v,k,call | call | call | call⟩ := reply.returnedAtSite
  all_goals
    obtain ⟨a,policy,made,out⟩ := call
    obtain ⟨_,number,args⟩ := record_of_made made record
    rw [number] at protect
  · exact False.elim ((by decide : Syscalls.Memory.Brk.number.toNat ≠ Spec.Llama2c.SYS_mprotect) protect)
  · exact False.elim ((by decide : Syscalls.Memory.Mmap.number.toNat ≠ Spec.Llama2c.SYS_mprotect) protect)
  · exact args.symm ▸ policy
  · exact False.elim ((by decide : Syscalls.Memory.Munmap.number.toNat ≠ Spec.Llama2c.SYS_mprotect) protect)

/-- Each file-backed mapped byte lies outside the requested interval. -/
theorem protect_file_outside {k a x mp file} (page : HeapProtectPage k a)
    (mapped : (Memory.space k).mappingAt? x = some mp) (backing : mp.kind.filePage? = some file) :
    x < a.arg1.toNat ∨ a.arg1.toNat + a.arg2.toNat ≤ x := by
  rw [page.length]
  change x < a.arg1.toNat ∨ a.arg1.toNat + 4096 ≤ x
  apply Classical.byContradiction
  intro outside
  have offset : x - a.arg1.toNat < 4096 := by omega
  obtain ⟨inside,found,_,kind⟩ := page.mapped _ offset
  rw [show a.arg1.toNat + (x - a.arg1.toNat) = x by omega,mapped] at found
  cases found
  rw [kind] at backing
  contradiction

/-- Each accepted mprotect of this invocation targets one private anonymous
    page in the actual pre-reply store. This covers success and errno replies. -/
def AllocatorMprotectAnon (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData)) : Prop :=
  ∀ {now x answers y c}, AllocatorInterior l instrs entry start stack now x →
    (linuxUserVM image instrs.knows).step x (.reply answers) = .next y [] →
    Ladder.completedSyscall Spec.P x.machine answers = some c → c.number = Spec.Llama2c.SYS_mprotect →
    HeapProtectPage x.machine.external c.arguments

theorem Walked.protectAnon {l entry start stack} (walked : Walked l entry start stack) :
    AllocatorMprotectAnon l entry start stack := by
  obtain ⟨i,_,_,_,physical⟩ := walked
  intro now x answers y c inside go record number
  exact protectPage_of_reply ((physical inside).1.acceptedReply go) record number

/-- Both properties of the same physical invocation and entry. -/
def AdmittedAllocatorFacts (f : Sym) (S : CallsSpec false) :=
  AdmittedProperty f S fun l entry start stack =>
    AllocatorStackBound l instrs entry start stack ∧ AllocatorMprotectAnon l entry start stack

theorem admittedFacts_of_contract {f : Sym} {S : CallsSpec false}
    (contract : SatisfiesCalls image f S) (member : f ∈ allocatorNames)
    (environment : ∀ c args k, S.pre c args k → CurrentQuiet k ∧ NoKvm k)
    (trace : ∀ c, ∃ selected rule, ∀ o rs, S.post c o rs → HeapTrace selected rule rs)
    (noExit : ∀ c tid t rs, ¬ S.exit c tid t rs) : AdmittedAllocatorFacts f S := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies
  have w := admitted_walk contract member environment trace noExit l entry start stack c args t pre enter ag run only floor sockets zombies
  exact ⟨w.stackBound,w.protectAnon⟩

end ProvableZdr.Mallocng.ScratchDepth.Interior
