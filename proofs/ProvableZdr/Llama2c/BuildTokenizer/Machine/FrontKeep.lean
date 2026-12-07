import ProvableZdr.Llama2c.BuildTokenizer.BuildMainStack
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreeFrame

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

/-- From the entry word of either table malloc up to the top of main's
    readable window. It contains the tokenizer's object, all six saved
    registers and main's return word. -/
def tableKeep (root path : Ptr) (keep : List Range) : List Range :=
  (root-1056,1112) :: (path,8) :: keep

/-- Add the entire caller window above the table malloc and the release
    tokenizer pathname to the native allocator's retained ranges. -/
theorem tableKeepReady {caller v m E H keep p}
    (entry : Build.MainHeap caller v m E H 0x418078 keep 32712 56)
    (layout : ReadCheckpoint.StdioLayout E 0x418078 caller.rsp 32712 56)
    (read : Readable m p 8) (high : caller.rsp.toNat ≤ p.toNat)
    (apart : ∀ r ∈ (ctxAddr,ctxSize) :: H.regions.map Region.range, NumDisjoint (p,8) r) :
    Build.MainHeap caller v m E H 0x418078 (tableKeep caller.rsp p keep) 32712 56 := by
  have win := entry.heap.window
  have floor := layout.stackBase
  have low := win.low
  have pathHeap : HeapHere E H 0x418078 ((p,8)::keep) m caller.rsp 32712 56 := by
    refine {entry.heap with keepOff := ?_, keepMapped := ?_}
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | rest
      · refine ⟨fun r member => apart _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,member,rfl⟩)),
            apart _ List.mem_cons_self, .inr ?_⟩
        change (errnoAddr (0x418078 : Ptr)).toNat + 4 ≤ p.toNat
        have small : (errnoAddr (0x418078 : Ptr)).toNat + 4 ≤ 0x419000 := by decide
        omega
      · exact entry.heap.keepOff x rest
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | rest
      · exact read
      · exact entry.heap.keepMapped x rest
  have retained := keepWindow pathHeap (k:=1056) (n:=1112) (by decide) (by decide) (by decide) entry.errno
  refine {entry with heap := retained, retained := ?_}
  intro x hx
  rcases List.mem_cons.mp hx with rfl | tail
  · have atLo : (caller.rsp-2080).toNat = caller.rsp.toNat-2080 := win.at_ (k:=2080) (by decide)
    have atGuard : (caller.rsp-1056).toNat = caller.rsp.toNat-1056 := win.at_ (k:=1056) (by decide)
    right
    change (caller.rsp-2080).toNat+1024 ≤ (caller.rsp-1056).toNat
    omega
  · rcases List.mem_cons.mp tail with rfl | rest
    · have atLo : (caller.rsp-2080).toNat = caller.rsp.toNat-2080 := win.at_ (k:=2080) (by decide)
      right
      change (caller.rsp-2080).toNat + 1024 ≤ p.toNat
      omega
    · exact entry.retained x rest

end ProvableZdr.Llama2c.BuildTokenizer.Machine
