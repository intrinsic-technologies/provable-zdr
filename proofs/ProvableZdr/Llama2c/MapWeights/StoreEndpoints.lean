import ProvableZdr.Llama2c.MapWeights.FaultSites
import ProvableZdr.Llama2c.MapWeights.Contract
import ProvableZdr.Llama2c.Img.Fn.memory_map_weights.Instrs
import ProvableZdr.Llama2c.BuildTokenizer.Represented

namespace ProvableZdr.Llama2c.MapWeights.Allocation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward

/-- The linked destination register, and the index at the MOVSS site, are
    read as 64-bit words of the register map at the actual faulting cursor. -/
def baseReg : Allocation → Nat
  | .descriptor .tokens | .descriptor .attentionOut | .descriptor .classifier => 0
  | .embedding => 7
  | _ => 2

def NullOperands (a : Allocation) (u : Thread KernelData) : Prop :=
  Llama2c.BuildTokenizer.Represented.WordAt u a.baseReg 0 ∧
    (a = .embedding → Llama2c.BuildTokenizer.Represented.WordAt u 1 0)


/-- The pinned store form at each null-destination PC: MOV qword [base],src
    (`movBase64`) and, for the embedding, MOVSS [RDI+4*RCX],XMM0 (`movssSib`). -/
def form : Allocation → StoreEndpoint
  | .descriptor .tokens => StoreForm.movBase64 0 3 0 (by decide +kernel)
  | .embedding => StoreForm.movssSib 0 0
  | .descriptor .key => StoreForm.movBase64 2 7 0 (by decide +kernel)
  | .descriptor .attentionOut => StoreForm.movBase64 0 2 0 (by decide +kernel)
  | .descriptor .classifier => StoreForm.movBase64 0 14 0 (by decide +kernel)
  | .descriptor .query => StoreForm.movBase64 2 1 0 (by decide +kernel)
  | .descriptor .value => StoreForm.movBase64 2 1 0 (by decide +kernel)
  | .descriptor .gate => StoreForm.movBase64 2 1 0 (by decide +kernel)
  | .descriptor .down => StoreForm.movBase64 2 1 0 (by decide +kernel)
  | .descriptor .up => StoreForm.movBase64 2 1 0 (by decide +kernel)

theorem form_bytes (a : Allocation) : a.form.bytes=a.storeBytes := by
  cases a with
  | embedding => rfl
  | descriptor f => cases f <;> rfl

theorem form_addr (a : Allocation) : a.form.addr=0 := by
  cases a with
  | embedding => decide
  | descriptor f => cases f <;> rfl

theorem form_width (a : Allocation) : a.form.width≤8 := by
  cases a with
  | embedding => decide
  | descriptor f => cases f <;> decide

theorem form_facts {a : Allocation} {u : Thread KernelData} (h : a.NullOperands u) : a.form.facts Img.instrs.knows u := by
  obtain ⟨base,index⟩ := h
  cases a with
  | embedding => exact ⟨base,index rfl⟩
  | descriptor f => cases f <;> exact base

/-- **The represented fatal store** at a null destination. -/
theorem faultThread (a : Allocation) {tid : Tid} {u : Thread KernelData}
    (pc : Thread.pc Img.image u=some a.faultPC) (regs : a.NullOperands u)
    (hole : (Memory.space u.cursor.store).mappingAt? 0=none) (stuck : u.step Img.image=.stuck)
    (task : CallsTaskEntry u.cursor.store tid) (fatal : Fatal u.cursor.store tid) :
    Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u) := by
  obtain ⟨⟨tk,proc,alone,grp,sig⟩,low⟩ := fatal
  have w := a.form_width
  have z : a.form.addr.toNat=0 := by rw [a.form_addr]; rfl
  have view {sp : AddressSpace} (hs : u.cursor.store.space? tk.space=some sp) : Memory.space u.cursor.store=sp := by
    have cs : u.cursor.store.currentSpace?=some sp := by
      unfold KernelData.currentSpace? KernelData.currentTask?
      rw [task.current]; simp only [Option.bind_some]; rw [alone.found]; exact hs
    unfold Memory.space; rw [cs]; rfl
  have unmapped : u.cursor.store.mappingAt? tk.space a.form.addr.toNat=none := by
    rw [z]
    unfold KernelData.mappingAt?
    cases hs : u.cursor.store.space? tk.space with
    | none => rfl
    | some sp => rw [←view hs]; exact hole
  have noGrowth : ∀ start count perms kind, StackGrowth.outcome u.cursor.store tk.space
      ((u.cursor.store.limits? tk).getD {}) a.form.addr.toNat≠.grows start count perms kind := by
    intro start count perms kind
    rw [z]
    cases hs : u.cursor.store.space? tk.space with
    | none => unfold StackGrowth.outcome; simp [hs]
    | some sp => exact (view hs ▸ low).outcome hs _ start count perms kind
  have site : StoreFaultSite Img.instrs.knows Img.image tid u a.faultPC a.form tk := by
    refine ⟨pc,a.form_bytes ▸ linkedStore a,form_facts regs,alone.found,stuck,?_,?_,unmapped⟩
    · rw [z]; unfold Memory.userLimit; omega
    · rw [z]; unfold BackingStore.pageSize; omega
  exact ⟨⟨a.faultPC,a.form,tk,proc,site,alone,grp,sig,fun _ => .inr noGrowth⟩⟩

/-- **A null result's first store ends the mapper's row** at the represented map. -/
theorem endAt (a : Allocation) {K : Knows} {p : Plan} {s : Frames} {tid : Tid} {u : Thread KernelData} {rs : Replies}
    {α : Type} (obs : KernelState → Decision → List α) (acc : List α)
    (pc : Thread.pc Img.image u=some a.faultPC) (regs : NullOperands a u)
    (hole : (Memory.space u.cursor.store).mappingAt? 0=none) (stuck : u.step Img.image=.stuck)
    (task : CallsTaskEntry u.cursor.store tid) (fatal : Fatal u.cursor.store tid) (history : Fault p tid u rs) :
    CallsEnd (K:=K) Img.image spec p s tid obs acc (acc++callsObserved obs rs) u := by
  obtain ⟨h⟩ := a.faultThread pc regs hole stuck task fatal
  exact CallsEnd.of_representedStoreFault rfl h history rfl

open Img.Fn.memory_map_weights
private theorem entryAt : Img.image.entry "memory_map_weights"=some ⟨fn,π⟩ :=
  Image.ofList_entry (code:=Img.code) Img.namesNodup (e:=⟨fn,π⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="memory_map_weights")) rfl

noncomputable def regMap (b i : Nat) := (((Img.instrs.fn _ ⟨fn,π⟩ entryAt).instrs b).drop i).2.map

theorem knownWord {u : Thread KernelData} {b i reg : Nat} {x : Value}
    (name : u.fn="memory_map_weights") (label : u.label=b) (index : u.index=i)
    (member : (reg,reg)∈regMap b i) (slot : u.cursor.scope[reg]?=some x) :
    Llama2c.BuildTokenizer.Represented.WordAt u reg (x.get 64) := by
  obtain ⟨f,a,j,c,s⟩ := u
  change f=_ at name
  change a=b at label
  change j=i at index
  subst f; subst a; subst j
  apply Llama2c.BuildTokenizer.Represented.wordAt
  refine ⟨reg,?_,slot⟩
  rw [Img.instrs.knows_of entryAt]
  exact member

end ProvableZdr.Llama2c.MapWeights.Allocation
