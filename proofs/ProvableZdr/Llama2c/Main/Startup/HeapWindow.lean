import ProvableZdr.Llama2c.Main.Startup.ReachedHeap
import ProvableZdr.Llama2c.Calls.Window

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Mallocng

variable {s c o rs d} (h : Input s c) (init : Initialized s c o rs) (main : MainInput s o d)
include h init main

/-- The entire 64 KiB loader stack below the launch RSP remains accessible
    and injective through the first main call. -/
theorem MainInput.stackWindow :
    Llama2c.Calls.Window d.mem (Boot.initialRsp s) 65536 0 := by
  have sp := (main.space h init).trans h.memory.space.symm
  have stack := h.stack.ofSpace sp
  exact ⟨by have := h.high; omega,by have := h.tables.range; omega,stack.read,stack.write,h.injective.of_space sp⟩

/-- The public allocator's scratch and its return slot at a reached call.
    Offsets are measured from the launch RSP, so the caller can use its
    hardware push and frame depth directly. -/
theorem MainInput.heapWindow {a : HeapCall} (depth offset : Nat)
    (sp : a.call.rsp = Boot.initialRsp s - BitVec.ofNat 64 offset) (env : a.E.code = Img.code)
    (tls : a.tp = 0x418078) (end_ : offset + depth ≤ 65536)
    (aboveTLS : 0x4180b0 + (offset + depth) ≤ (Boot.initialRsp s).toNat) :
    StackOk a d.mem depth ∧
    NumDisjoint (a.tp,8) (scratchBase a depth,depth+8) ∧
    NumDisjoint (errnoAddr a.tp,4) (scratchBase a depth,depth+8) := by
  let raw := Boot.initialRsp s
  have window := main.stackWindow h init
  have pos : scratchBase a depth = raw-BitVec.ofNat 64 (offset+depth) := by
    rw [scratchBase,sp,BitVec.sub_sub,BitVec.ofNat_add]
  have atStack := window.at_ (k:=offset+depth) end_
  have atCall := window.at_ (k:=offset) (by omega)
  have rd := window.readAt (k:=offset+depth) (n:=depth) end_ (by omega)
  have wr := window.writeAt (k:=offset+depth) (n:=depth) end_ (by omega)
  refine ⟨⟨?_,pos ▸ rd,env ▸ pos ▸ wr⟩,Or.inl ?_,Or.inl ?_⟩
  · rw [sp,atCall]; omega
  all_goals rw [tls]; change _ ≤ (scratchBase a depth).toNat; rw [pos,atStack]
  · change 0x418078+8 ≤ _; omega
  · change 0x4180ac+4 ≤ _; omega

/-- R11's three entry windows discharge the geometry from a single caller
    offset when free's deepest 2,176-byte window fits. -/
theorem MainInput.allocatorWindows {a : HeapCall} (offset : Nat)
    (sp : a.call.rsp = Boot.initialRsp s - BitVec.ofNat 64 offset) (env : a.E.code = Img.code)
    (tls : a.tp = 0x418078) (end_ : offset + freeScratch ≤ 65536)
    (aboveTLS : 0x4180b0 + (offset + freeScratch) ≤ (Boot.initialRsp s).toNat) :
    ∀ depth ∈ [stackScratch,callocScratch,freeScratch], StackOk a d.mem depth ∧
      NumDisjoint (a.tp,8) (scratchBase a depth,depth+8) ∧
      NumDisjoint (errnoAddr a.tp,4) (scratchBase a depth,depth+8) := by
  intro depth member
  have upper : depth ≤ freeScratch := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> decide
  exact main.heapWindow h init depth offset sp env tls (by omega) (by omega)

end ProvableZdr.Llama2c.Main.Startup
