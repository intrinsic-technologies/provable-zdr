import ProvableZdr.Llama2c.ChatLoop.Public.Again
import ProvableZdr.Llama2c.Calls.HeapApart
import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation

namespace ProvableZdr.Llama2c.ChatLoop.Activation
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Stdio Mallocng
open Llama2c.Calls

/-- C: the launch stack and its permissions at the reached store. The deepest
    formatter byte is 3,704 bytes below chat's incoming CALL stack pointer. -/
abbrev WindowAt (c : Call) (m : KernelData) := Window m c.rsp 3704 0

theorem promptRoom {c m} (win : WindowAt c m) : Prompt.Room m (Alloc.sp c) := by
  have start : Prompt.base (Alloc.sp c)=c.rsp-3704 := by unfold Prompt.base Alloc.sp Alloc.bottom; bv_omega
  rw [Prompt.Room,start]
  exact ⟨win.readAt (k:=3704) (by decide) (by decide),win.writeAt (k:=3704) (by decide) (by decide),
    fun x y _ _ => win.injective x y trivial trivial⟩

theorem scanRoom {c m v} (win : WindowAt c m) (sp : word v 4=Alloc.sp c) : Decode.Scan.Room v m := by
  have start : Decode.Scan.bottom v=c.rsp-3496 := by unfold Decode.Scan.bottom; rw [sp]; unfold Alloc.sp Alloc.bottom; bv_omega
  rw [Decode.Scan.Room,start]
  exact ⟨win.readAt (k:=3496) (by decide) (by decide),win.writeAt (k:=3496) (by decide) (by decide),
    fun x y _ _ => win.injective x y trivial trivial⟩

theorem frameAligned {c m} (win : WindowAt c m) (abi : c.rsp.toNat%16=8) : (Alloc.sp c).toNat%16=0 := by
  have eq : Alloc.sp c=c.rsp-2376 := by unfold Alloc.sp Alloc.bottom; bv_omega
  have pos : (c.rsp-2376).toNat=c.rsp.toNat-2376 := win.at_ (k:=2376) (by decide)
  rw [eq,pos]
  have low := win.low
  change 3704≤c.rsp.toNat at low
  omega

/-- All static FILE cells and buffers lie below this address. -/
theorem staticApart {c m} {p : Ptr} {n : Nat} (win : WindowAt c m) (high : 0x419000≤(Alloc.sp c).toNat)
    (below : p.toNat+n≤0x418000) : Apart m p n (Prompt.base (Alloc.sp c)) 3648 := by
  have room := promptRoom win
  have addr := room.base_toNat (j:=1328) (by decide)
  have pos : (Alloc.sp c-1328).toNat=(Alloc.sp c).toNat-1328 := addr.2
  apply win.injective.apart (Nat.le_trans below (by decide)) room.low
  exact .inl (by change p.toNat+n≤(Alloc.sp c-1328).toNat; omega)

/-- C: the stack lies in a foreign range of the reached heap environment. -/
abbrev ForeignStack (c : Call) (E : HeapEnv) := FileHeap.Foreign E (c.rsp-3704) 3704

theorem stackApart {c m E H s files phase} (win : WindowAt c m) (high : 0x419000≤(Alloc.sp c).toNat)
    (foreign : ForeignStack c E) (heap : HeapInv E m H) (io : StdioInv s (FileHeap.owns H) files phase m) :
    StackApart m files [(Prompt.base (Alloc.sp c),3648)] := by
  have static := fun {p : Ptr} {n : Nat} (h : p.toNat+n≤0x418000) => staticApart win high h
  constructor
  · intro r hr w hw
    obtain rfl := List.mem_singleton.mp hw
    apply static
    have bounds : ∀ r∈Refill.globalWords, r.1.toNat+r.2/8≤0x418000 := by decide +kernel
    exact bounds r hr
  · intro p hp w hw
    obtain rfl := List.mem_singleton.mp hw
    rcases hp with rfl|rfl|rfl|⟨f,hf,rfl⟩
    · exact static (by decide)
    · exact static (by decide)
    · exact static (by decide)
    · have owned := (io.heapFiles f hf).2.1
      have rd := (FileHeap.allocationAccess heap owned).1
      have apart := alloc_apart heap win.injective owned rd.1 win.read.1 foreign
      have start : Prompt.base (Alloc.sp c)=c.rsp-3704 := by unfold Prompt.base Alloc.sp Alloc.bottom; bv_omega
      rw [start]
      exact ((apart.sub win.read.1 (Nat.le_refl _) (by change (c.rsp-3704).toNat+3648≤(c.rsp-3704).toNat+3704; omega)).symm.sub rd.1
        (Nat.le_refl _) (by unfold fileBytes allocationBytes bufferBytes ungetBytes; omega)).symm

end ProvableZdr.Llama2c.ChatLoop.Activation
