import ProvableZdr.Llama2c.ReadCheckpoint.OffsetFrame
import ProvableZdr.Llama2c.ReadCheckpoint.OffsetGeometry
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Fseek
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Ftell

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

namespace FileLive

theorem seekRetained {q H c fs size} (h : FileLive q H (Fseek.fp c) c.rsp fs size c.mem) :
    RegularRetained c.mem (Fseek.fp c) [⟨Fseek.fp c,.checkpoint⟩] (Fseek.fileWrites c) := by
  let p := Fseek.fp c
  have lim : p.toNat+allocationBytes≤Memory.userLimit := (FileHeap.allocationAccess h.heap.inv h.owned).1.1
  have err : FileHeap.Foreign q.E (0x4180ac : Ptr) 4 := ⟨_,h.layout.dataSeg,by decide,by decide⟩
  apply regularWrites h.heap.window lim (alloc_foreign h.heap.inv h.owned h.layout.stackForeign)
    (Nat.le_trans (by decide : dataBase+dataLen≤0x419000) h.layout.stackBase)
    (alloc_foreign h.heap.inv h.owned h.layout.data).symm (alloc_foreign h.heap.inv h.owned err).symm
  have field_ (off n : Nat) (fits : off+n≤104) : CheckpointFilePart p (p+BitVec.ofNat 64 off,n) := by
    change (p.toNat≤(p+BitVec.ofNat 64 off).toNat ∧ (p+BitVec.ofNat 64 off).toNat+n≤p.toNat+1264) ∧ _
    have addr := toNat_add_ofNat lim (i:=off) (by change off<1264; omega)
    dsimp only [Prod.fst,Prod.snd]; rw [addr]; omega
  intro x hx
  simp only [Fseek.fileWrites,List.mem_cons,List.not_mem_nil,or_false] at hx
  right; left
  rcases hx with rfl|rfl|rfl|rfl
  · exact field_ 32 16 (by decide)
  · exact field_ 56 8 (by decide)
  · simpa using field_ 0 4 (by decide)
  · exact field_ 8 16 (by decide)

theorem afterSeek {q H a o rs fs size}
    (h : FileLive q H (Fseek.fp a.caller) a.caller.rsp fs size a.caller.mem)
    (ready : Fseek.Public.Ready a) (post : Fseek.Public.Post a o rs) :
    FileLive q H (Fseek.fp a.caller) a.caller.rsp fs size o.store := by
  have k := OffsetFrame.seek post
  have writes := Basic.Frame.fseek_survives ready post
  have heap := h.heap
  have safe : ∀ x∈[(a.caller.rsp-32,32),(word a.caller.args 7,Musl.Stdio.fileBytes)], HeapSafe H q.tp x := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact heap.windowSafe ⟨32,by decide,by dsimp; omega,rfl⟩
    · exact allocSafe heap.inv h.owned ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes≤allocationBytes) _⟩
        (h.layout.tpFile heap.inv h.owned) ready.rep.readable.1
  exact {h with
    sizeWrite := Musl.Stdio.Exit.writableOfSpace k.view h.sizeWrite
    returnWrite := Musl.Stdio.Exit.writableOfSpace k.view h.returnWrite
    heap := heapSurvives heap (initOfAlloc heap.inv h.owned) writes safe k.view k.files (k.sys heap.sys)
    stdio := post.preserve ready h.stdio (h.slots rfl) h.seekRetained
    current := k.current.trans h.current}

theorem afterTell {q H a o rs fs size}
    (h : FileLive q H (Ftell.fp a.caller) a.caller.rsp fs size a.caller.mem)
    (ready : Ftell.Public.Ready a) (post : Ftell.Public.Post a o rs) :
    FileLive q H (Ftell.fp a.caller) a.caller.rsp fs size o.store := by
  have k := OffsetFrame.tell post
  have writes := Basic.Frame.ftell_survives ready post
  have stack := h.slots (c:=a.caller) rfl
  have away := stack.restrict rfl (fun x (hx : x∈StackWords.ranges a.caller (Fflush.spills a.caller)) =>
    List.mem_append_left _ hx)
  exact {h with
    sizeWrite := Musl.Stdio.Exit.writableOfSpace k.view h.sizeWrite
    returnWrite := Musl.Stdio.Exit.writableOfSpace k.view h.returnWrite
    heap := heapSurvives h.heap (initOfAlloc h.heap.inv h.owned) writes
      (fun _ hx => List.mem_singleton.mp hx ▸ h.heap.windowSafe ⟨24,by decide,by dsimp; omega,rfl⟩)
      k.view k.files (k.sys h.heap.sys)
    stdio := post.preserve h.stdio away
    current := k.current.trans h.current}

end FileLive

end ProvableZdr.Llama2c.ReadCheckpoint
