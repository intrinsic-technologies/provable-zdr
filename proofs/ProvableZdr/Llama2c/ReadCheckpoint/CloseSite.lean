import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- Keep read_checkpoint's stack above the nested call, fclose's own saved
words, the group size, and musl's static stream objects and globals. -/
def closeKeep (rsp : Ptr) (above : Nat) : List Range :=
  FileHeap.staticRanges ++ [(0x417324, 4), (rsp, above)] ++
    (List.range 4).map (fun i => (rsp - BitVec.ofNat 64 (8*i), 8))

def regularCloseContext (kind : Musl.Stdio.FileKind) (inode : FileId) (c : Call) (s : Session) (E : HeapEnv) (H : HeapState) (tp : Ptr)
    (above : Nat) (phase : InputPhase) : Fclose.InvariantContext :=
  let a : Fclose.Context := ⟨c, kind, inode, E, H, tp, closeKeep c.rsp above, 0, 0, Fclose.fp c⟩
  ⟨a, s, [Fclose.victim a], [], .only rfl rfl rfl, phase⟩

def closeContext (c : Call) (s : Session) (E : HeapEnv) (H : HeapState) (tp : Ptr)
    (above : Nat) (phase : InputPhase) : Fclose.InvariantContext :=
  regularCloseContext .checkpoint s.ckpt c s E H tp above phase

private theorem closeStaticMem {rsp : Ptr} {above : Nat} {x : Range} (hx : x ∈ FileHeap.staticRanges) :
    x ∈ closeKeep rsp above := List.mem_append_left _ (List.mem_append_left _ hx)

private theorem closeSlotMem {c : Call} {above : Nat} (i : Fflush.Slot) (hi : i.val ≤ 3) :
    (StackWords.slot c i, 8) ∈ closeKeep c.rsp above := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by omega), rfl⟩

private theorem closeKeepScratch {c : Call} {above : Nat} (w : Window c.mem c.rsp 2208 above)
    (high : 0x419000 ≤ c.rsp.toNat - 2208) {x : Range} (hx : x ∈ closeKeep c.rsp above) :
    NumDisjoint x (c.rsp - BitVec.ofNat 64 2208, freeScratch) := by
  have base := w.at_ (k := 2208) (Nat.le_refl _)
  have low := w.low
  unfold closeKeep at hx
  unfold NumDisjoint freeScratch
  dsimp only
  rw [base]
  rcases List.mem_append.mp hx with earlier | stack
  · rcases List.mem_append.mp earlier with fixed | other
    · have lim : ∀ r ∈ FileHeap.staticRanges, r.1.toNat + r.2 ≤ 0x419000 := by decide +kernel
      exact .inl (Nat.le_trans (lim _ fixed) high)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at other
      rcases other with rfl | rfl
      · exact .inl (Nat.le_trans (by decide) high)
      · exact .inr (by dsimp; omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp stack
    have small := List.mem_range.mp hi
    dsimp only
    rw [w.at_ (k := 8*i) (by omega)]
    omega

private theorem closeStatics {c : Call} {kind inode s E H tp above phase}
    (geo : StdioLayout E tp c.rsp 2208 above) (inv : HeapInv E c.mem H)
    (own : FileHeap.owns H c.mem (Fclose.fp c) allocationBytes) :
    FcloseStatics (regularCloseContext kind inode c s E H tp above phase).toContext 2208 above := by
  refine ⟨geo.instructions, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨lo,hi⟩ := staticObjects_in r hr
    exact dataForeign geo.data lo hi
  · intro p k hk
    obtain ⟨_,_,lo,hi⟩ := statics_in (p,k) hk
    exact dataForeign geo.data lo hi
  · intro p k hk
    apply closeStaticMem
    simp only [Fclose.statics, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [FileHeap.staticRanges]
  · intro p bits member
    obtain ⟨lo,hi⟩ := globalWords_in (p,bits) member
    exact dataForeign geo.data lo hi
  · intro p bits member _
    obtain ⟨base, n, off, mem, eq, fit⟩ := FileHeap.staticWordsCovered member
    exact ⟨base, n, off, closeStaticMem mem, eq, fit⟩
  · intro x hx
    have limits : ∀ r ∈ fcloseKept, dataBase ≤ r.1.toNat ∧ r.1.toNat+r.2 ≤ dataBase+dataLen := by decide +kernel
    obtain ⟨lo,hi⟩ := limits x hx
    exact ⟨geo.dataOut hi, StdioLayout.fileApart inv own (dataForeign geo.data lo hi)⟩

abbrev checkpointFileContext (c : Call) (inode : FileId) (E : HeapEnv) (H : HeapState) (tp : Ptr)
    (above : Nat) : Fclose.Context :=
  ⟨c, .checkpoint, inode, E, H, tp, closeKeep c.rsp above, 0, 0, Fclose.fp c⟩

/-- Heap admission for the FILE allocation at the reader's actual fclose. -/
theorem checkpointCloseHeap {c : Call} {inode E H tp above}
    (geo : StdioLayout E tp c.rsp 2208 above)
    (heap : HeapHere E H tp (closeKeep c.rsp above) c.mem c.rsp 2208 above)
    (own : FileHeap.owns H c.mem (Fclose.fp c) allocationBytes)
    (top : 8 ≤ above) (align : c.rsp.toNat % 16 = 8) (fs : word c.args 53 = tp) (df : c.args[22].get 1 = 0) :
    FcloseHeapFacts (checkpointFileContext c inode E H tp above) 2208 above := by
  refine ⟨heap, by decide, geo.codeEq, fs, align, geo.errnoOut, df, own, geo.tpFile heap.inv own, geo.headSafe heap.inv,
      fun _ hx => closeKeepScratch heap.window geo.stackBase hx, ?_, closeSlotMem, closeStaticMem (by decide)⟩
  intro i hi
  change FileHeap.Foreign E (StackWords.slot c i) 8
  rw [Window.slot_eq c rfl i]
  exact heap.window.foreignAt geo.stackForeign (by omega) (by omega)

/-- Assemble the five fclose caller records for the sole regular FILE,
using its descriptor and the exhausted read buffer. -/
theorem regularCloseCaller {c : Call} {kind inode s E H tp above phase}
    (regular : kind=.checkpoint ∨ kind=.tokenizer) (target : kind.target s.pty s.ckpt s.tok=.file inode)
    (geo : StdioLayout E tp c.rsp 2208 above)
    (heap : HeapHere E H tp (closeKeep c.rsp above) c.mem c.rsp 2208 above)
    (stdio : StdioInv s (FileHeap.owns H) [⟨Fclose.fp c, kind⟩] phase c.mem)
    (top : 8 ≤ above) (ret : c.Returnable) (read : Fflush.consumed c.mem (Fclose.fp c))
    (align : c.rsp.toNat % 16 = 8) (fs : word c.args 53 = tp) (df : c.args[22].get 1 = 0)
    (timer : NoArmedTimer c.mem) :
    FcloseCaller (regularCloseContext kind inode c s E H tp above phase).toContext 2208 above := by
  obtain ⟨_,own,rep,fd⟩ := stdio.heapFiles ⟨Fclose.fp c,kind⟩ (by simp)
  have links := stdio.links
  change memLoad c.mem ListAdd.head 64 = Fclose.fp c ∧ field c.mem (Fclose.fp c) 104 64 = 0 ∧
    field c.mem (Fclose.fp c) 112 64 = 0 at links
  have limits : ∀ x ∈ listGlobals, dataBase ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ dataBase + dataLen := by decide +kernel
  refine ⟨⟨heap.window, by decide, top, rep, geo.fileOut heap.inv own rep heap.window, ret, read, regular⟩,
    ⟨links.2.1, links.2.2, stdio.listHead.1, stdio.listHead.2, links.1, stdio.needLocks.1, stdio.needLocks.2,
      stdio.listLock.1, stdio.listLock.2, fun x hx => geo.dataOut (limits x hx).2, fun x hx =>
        StdioLayout.fileApart heap.inv own (dataForeign geo.data (limits x hx).1 (limits x hx).2)⟩,
    ⟨heap, by decide, geo.codeEq, fs, align, geo.errnoOut, df, own, geo.tpFile heap.inv own, geo.headSafe heap.inv,
      fun _ hx => closeKeepScratch heap.window geo.stackBase hx, ?_, closeSlotMem, closeStaticMem (by decide)⟩,
    ⟨target ▸ fd,heap.sys.ready,timer⟩, closeStatics geo heap.inv own⟩
  intro i hi
  change FileHeap.Foreign E (StackWords.slot c i) 8
  rw [Window.slot_eq c rfl i]
  exact heap.window.foreignAt geo.stackForeign (by omega) (by omega)

theorem checkpointCloseCaller {c : Call} {s E H tp above phase}
    (geo : StdioLayout E tp c.rsp 2208 above)
    (heap : HeapHere E H tp (closeKeep c.rsp above) c.mem c.rsp 2208 above)
    (stdio : StdioInv s (FileHeap.owns H) [⟨Fclose.fp c, .checkpoint⟩] phase c.mem)
    (top : 8 ≤ above) (ret : c.Returnable) (read : Fflush.consumed c.mem (Fclose.fp c))
    (align : c.rsp.toNat % 16 = 8) (fs : word c.args 53 = tp) (df : c.args[22].get 1 = 0)
    (timer : NoArmedTimer c.mem) :
    FcloseCaller (closeContext c s E H tp above phase).toContext 2208 above :=
  regularCloseCaller (.inl rfl) rfl geo heap stdio top ret read align fs df timer

end ProvableZdr.Llama2c.ReadCheckpoint
