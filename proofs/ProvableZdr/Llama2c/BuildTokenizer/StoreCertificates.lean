import ProvableZdr.Llama2c.BuildTokenizer.ZeroMapping
import ProvableZdr.Llama2c.BuildTokenizer.Represented
import ProvableZdr.Llama2c.BuildTokenizer.FaultProcess
import X86Proofs.Program.ImageSections

namespace ProvableZdr.Llama2c.BuildTokenizer

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The first destination write on each tokenizer allocation-failure path. -/
inductive NullStore where
  | table
  | byteCopy (src : BitVec 64)
  | quadCopy (src count : BitVec 64)
  | scalar
  | sorted
  | bos
  | scratch

namespace NullStore

def pc : NullStore → BitVec 64
  | .table => 0x4044a4
  | .byteCopy _ => 0x40c4c6
  | .quadCopy _ _ => 0x40c4be
  | .scalar => 0x40eff0
  | .sorted => 0x404a04
  | .bos => 0x404817
  | .scratch => 0x4048fe

def form : NullStore → StoreForm
  | .table => .movR14 0
  | .byteCopy src => .movsb src 0
  | .quadCopy src count => .repMovsq src 0 count
  | .scalar => .movSibByte 0 1
  | .sorted => .movEdxDisp8 0
  | .bos => .movImmRbp 0
  | .scratch => .movByteRdx 0

theorem linked (site : NullStore) : ∀ y∈codeRange site.pc site.form.bytes, y∈Img.image.code := by
  apply codeRange_sub_section (s:=Img.load1Section) (sections:=Img.sections) (by exact List.mem_cons_self)
    (site.pc.toNat-0x401000) site.form.bytes.length
  all_goals cases site <;> simp only [pc,form,StoreForm.movsb,StoreForm.repMovsq,StoreForm.ofDecode] <;> decide +kernel

private theorem pageIndex (site : NullStore) : site.form.addr.toNat / BackingStore.pageSize = 0 := by
  cases site <;> simp only [form,StoreForm.movsb,StoreForm.repMovsq,StoreForm.ofDecode] <;> rfl

/-- The loader's non-growing low mappings rule out repairing any of the
    seven destinations, including the sorted-table field at address eight. -/
theorem refused (site : NullStore) {m : KernelData} {tid task}
    (cur : m.current=some tid) (found : m.task? tid=some task)
    (low : VectorNull.LowPages (Memory.space m)) (inputs : StepInputs) :
    StoreGrowthRefused m task site.form.addr inputs := by
  right
  intro start count perm kind grew
  unfold StackGrowth.outcome at grew
  cases sel : m.space? task.space with
  | none => simp [sel] at grew
  | some sp =>
    have eq : Memory.space m=sp := by simp [Memory.space,KernelData.currentSpace?,KernelData.currentTask?,cur,found,sel]
    rw [eq] at low
    simp only [sel,site.pageIndex] at grew
    split at grew <;> try contradiction
    cases next : sp.mappings.getEntryGT? 0 with
    | none => simp [next] at grew
    | some pair =>
      obtain ⟨f,mp⟩ := pair
      simp [next,low.first next] at grew

theorem faultSite (site : NullStore) {tid task} {u : Thread KernelData}
    (atPc : Thread.pc Img.image u=some site.pc) (op : site.form.facts Img.instrs.knows u)
    (cur : u.cursor.store.current=some tid) (found : u.cursor.store.task? tid=some task)
    (stuck : u.step Img.image=.stuck) (zero : (Memory.space u.cursor.store).mappingAt? 0=none) :
    StoreFaultSite Img.instrs.knows Img.image tid u site.pc site.form task := by
  refine ⟨atPc,site.linked,op,found,stuck,?_,?_,?_⟩
  · cases site <;> simp only [form,StoreForm.movsb,StoreForm.repMovsq,StoreForm.ofDecode] <;> decide
  · cases site <;> simp only [form,StoreForm.movsb,StoreForm.repMovsq,StoreForm.ofDecode] <;> decide
  · cases sel : u.cursor.store.space? task.space with
    | none => simp [KernelData.mappingAt?,sel]
    | some sp =>
      have eq : Memory.space u.cursor.store=sp := by
        simp [Memory.space,KernelData.currentSpace?,KernelData.currentTask?,cur,found,sel]
      rw [eq] at zero
      simpa [KernelData.mappingAt?,sel,AddressSpace.mappingAt?,site.pageIndex] using zero

/-- The represented fault uses the task and process in the actual store.
    The two MOVS forms additionally require a readable source. -/
def certificate (site : NullStore) {tid task proc} {u : Thread KernelData}
    (atPc : Thread.pc Img.image u=some site.pc) (op : site.form.facts Img.instrs.knows u)
    (stuck : u.step Img.image=.stuck) (zero : (Memory.space u.cursor.store).mappingAt? 0=none)
    (cur : u.cursor.store.current=some tid) (alone : StagedKillAlone u.cursor.store tid task proc)
    (exit : proc.groupExit=none) (fatal : Engine.forcedHandler proc task Signal.SIGSEGV=none)
    (low : VectorNull.LowPages (Memory.space u.cursor.store)) :
    StoreFaultThread Img.instrs.knows Img.image tid u :=
  ⟨site.pc,site.form,task,proc,site.faultSite atPc op cur alone.found stuck zero,alone,exit,fatal,
    site.refused cur alone.found low⟩

theorem thread (site : NullStore) {tid} {u : Thread KernelData}
    (atPc : Thread.pc Img.image u=some site.pc) (op : site.form.facts Img.instrs.knows u)
    (stuck : u.step Img.image=.stuck) (hole : (Memory.space u.cursor.store).mappingAt? 0=none)
    (cur : u.cursor.store.current=some tid) (process : FaultProcess u.cursor.store tid)
    (low : VectorNull.LowPages (Memory.space u.cursor.store)) :
    Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u) := by
  obtain ⟨task,proc,alone,exit,fatal,_⟩ := process
  exact ⟨site.certificate atPc op stuck hole cur alone exit fatal low⟩

end NullStore
end ProvableZdr.Llama2c.BuildTokenizer
