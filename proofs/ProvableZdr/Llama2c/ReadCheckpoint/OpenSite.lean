import ProvableZdr.Llama2c.ReadCheckpoint.OpenLiteralsLaunch
import ProvableZdr.Llama2c.ReadCheckpoint.OpenEntryStores
import ProvableZdr.Llama2c.Calls.FopenSite
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout
import ProvableZdr.Llama2c.ReadCheckpoint.Plan
import ProvableZdr.Mallocng.Launch

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

def openStaticKeep : List Range := FileHeap.staticRanges ++ fdopenGlobals ++
  [(ModeSearch.allowed,8), (readMode,10), (0x417324,4)]

def openKeep (c : Call) (above : Nat) : List Range :=
  openStaticKeep ++ [(c.rsp, above)] ++
    (List.range 5).map (fun i => (c.rsp - BitVec.ofNat 64 (8*i), 8)) ++
    (List.range 4).map (innerWord c)

def openContext (c : Call) (initial : KernelState) (entryTid : Tid) (body : List UInt8) (s : Session)
    (E : HeapEnv) (H : HeapState) (tp : Ptr) (above : Nat) (phase : InputPhase) : Fopen.InvariantContext :=
  let a : Fopen.Context := ⟨atFopen c, initial, entryTid, body, s.ckpt, s.tok, false,
    E, H, tp, openKeep (atFopen c) above, 0⟩
  ⟨a, s, [], .empty rfl, phase⟩

private theorem openStaticMem {c : Call} {above : Nat} {x : Range} (mem : x ∈ openStaticKeep) :
    x ∈ openKeep c above := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ mem))

theorem openKeepScratch {c : Call} {above : Nat} (w : Window c.mem c.rsp 1120 above)
    (high : 0x419000 ≤ c.rsp.toNat - 1120) {x : Range} (hx : x ∈ openKeep c above) :
    NumDisjoint x (c.rsp - BitVec.ofNat 64 1120, stackScratch) := by
  have low := w.low
  unfold openKeep at hx
  unfold NumDisjoint stackScratch
  dsimp only
  rw [w.base]
  rcases List.mem_append.mp hx with earlier | inner
  · rcases List.mem_append.mp earlier with prior | outer
    · rcases List.mem_append.mp prior with fixed | stack
      · have lim : ∀ r ∈ openStaticKeep, r.1.toNat + r.2 ≤ 0x419000 := by decide +kernel
        exact .inl (Nat.le_trans (lim _ fixed) high)
      · obtain rfl := List.mem_singleton.mp stack
        exact .inr (by dsimp; omega)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp outer
      have small := List.mem_range.mp hi
      dsimp only
      rw [w.at_ (k := 8*i) (by omega)]
      omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp inner
    have small := List.mem_range.mp hi
    change _ ≤ _ ∨ _ ≤ (c.rsp - BitVec.ofNat 64 (48+8*i)).toNat
    exact .inr (by rw [w.at_ (by omega)]; omega)

theorem checkpointOpenSite {reader initial entryTid body s E H tp above phase tid}
    (geo : StdioLayout E tp (atFopen reader).rsp 1120 above)
    (heap : HeapHere E H tp (openKeep (atFopen reader) above) (entryStore reader) (atFopen reader).rsp 1120 above)
    (mallocRoom : DataRoom (entryStore reader) H (Budget.need allocationBytes))
    (lit : OpenLiterals (entryStore reader))
    (stdio : StdioInv s (FileHeap.owns H) [] phase (entryStore reader))
    (top : 8 ≤ above) (ret : (atFopen reader).Returnable) (align : reader.rsp.toNat % 16 = 8)
    (fs : word reader.args 53 = tp) (df : reader.args[22].get 1 = 0)
    (files : Spec.Llama2c.FilesAre initial entryTid body s.ckpt s.tok)
    (sameFS : (entryStore reader).fileSystem = initial.external.fileSystem)
    (resources : Nonempty (OpenEntry.KernelRoom (Fopen.input (atFopen reader)) (word reader.args 7) false))
    (tidAt : (entryStore reader).current = some tid) (timer : NoArmedTimer (entryStore reader)) :
    (Fopen.invariantSpec tid).pre (openContext reader initial entryTid body s E H tp above phase)
      (fopenArgs reader.args) (entryStore reader) := by
  let c := atFopen reader
  let a := openContext reader initial entryTid body s E H tp above phase
  have w : Window c.mem c.rsp 1120 above := heap.window
  have staticKept {x : Range} (hx : x ∈ openStaticKeep) : x ∈ a.keep := openStaticMem hx
  have fixed {x : Range} (hx : x ∈ FileHeap.staticRanges) : x ∈ a.keep :=
    staticKept (List.mem_append_left _ (List.mem_append_left _ hx))
  have gl {x : Range} (hx : x ∈ fdopenGlobals) : x ∈ a.keep :=
    staticKept (List.mem_append_left _ (List.mem_append_right _ hx))
  have low := w.low
  have childAlign : (c.rsp - BitVec.ofNat 64 96).toNat % 16 = 8 := by
    change ((reader.rsp - 96) - 96 : Ptr).toNat % 16 = 8
    rw [BitVec.sub_sub]
    change (reader.rsp - 192 : Ptr).toNat % 16 = 8
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
    change (2^64 - 192 + reader.rsp.toNat) % 16 = 8
    omega
  have caller : FopenCaller a.toContext 1120 above := by
    refine ⟨w,Nat.le_refl _,top,heap,geo.codeEq,fs,geo.errnoOut,geo.stackForeign,lit.mode,
      geo.dataOut (by decide),geo.dataOut (by decide : readMode.toNat+10 ≤ dataBase+dataLen),?_,?_,childAlign,mallocRoom,
      fun _ hx => openKeepScratch w geo.stackBase hx⟩
    · intro i hi
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by omega), rfl⟩
    · intro i hi
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
  have statics : FopenStatics a.toContext 1120 above := by
    have lim : ∀ r ∈ fdopenGlobals, r.1.toNat + r.2 ≤ dataBase + dataLen := by decide +kernel
    exact ⟨geo.instructions, fun x hx => geo.dataOut (lim x hx), staticKept (by decide), staticKept (by decide : (readMode,10) ∈ openStaticKeep),
      fun x hx => gl hx, dataForeign geo.data (by decide) (by decide), stdio.listHead.2, stdio.noThreads.2,
      lit.reader, stdio.links, stdio.needLocks.2, stdio.listLock.2⟩
  have data : FopenData a.toContext 1120 above := by
    refine ⟨geo.data, Nat.le_trans (by decide) geo.stackBase, ?_, fun x hx => fixed hx⟩
    change (errnoAddr tp).toNat + 4 ≤ dataBase ∨ dataBase + dataLen ≤ (errnoAddr tp).toNat
    rw [geo.tpEq]; decide
  exact fopenSite a rfl caller statics data rfl ⟨rfl,rfl⟩ tidAt ret df files sameFS resources heap.sys.ready timer rfl stdio

end ProvableZdr.Llama2c.ReadCheckpoint
