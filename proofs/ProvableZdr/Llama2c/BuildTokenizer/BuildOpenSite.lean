import ProvableZdr.Llama2c.BuildTokenizer.BuildBeforeOpen
import ProvableZdr.Llama2c.ReadCheckpoint.OpenSite
import ProvableZdr.Llama2c.ReadCheckpoint.StdioContracts
import ProvableZdr.Mallocng.Calloc.Contract
import ProvableZdr.Llama2c.BuildTokenizer.DataLimit

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng
open Llama2c.ReadCheckpoint (StdioLayout OpenLiterals openKeep openStaticKeep readMode)

structure OpenEnv where
  initial : KernelState
  tid : Tid
  input : List UInt8
  streams : Session
  env : HeapEnv
  heap : HeapState
  tp : Ptr
  above : Nat
  phase : InputPhase
  /-- The caller's heap account at the k-th piece; the row instantiates R35's history. -/
  acct : HeapState → Nat → Prop := fun _ _ => True
  /-- The account before the pieces, after `j` of the vocabulary table, score table and FILE requests. -/
  front : HeapState → Nat → Prop := fun _ _ => True

/-- The three requests before the pieces: both tables, then fopen's FILE. -/
def frontRequest (j : Nat) : Nat := if j=0 then 256000 else if j=1 then 128000 else 1264

/-- What the row's heap account must provide: room for any call under the
data limit, one step per front request and per successful small piece. -/
structure AcctRules (e : OpenEnv) : Prop where
  room : ∀ H k m, e.acct H k → k ≤ 32000 → TokDataLimit m → ∀ need, need ≤ 76000 → DataRoom m H need
  step : ∀ H J k r n, e.acct H k → n ≤ 28 → r ≠ 0 → Budget.CallCharge (some n) r H J →
    J.dataBase = H.dataBase → e.acct J (k+1)
  frontRoom : ∀ H j m, e.front H j → j < 3 → TokDataLimit m → ∀ need, need ≤ 76000 → DataRoom m H need
  frontStep : ∀ H J j r, e.front H j → j < 3 → Budget.CallCharge (some (frontRequest j)) r H J →
    J.dataBase = H.dataBase → e.front J (j+1)
  frontDone : ∀ H, e.front H 3 → e.acct H 0

def OpenEnv.context (e : OpenEnv) (c : Call) : Fopen.InvariantContext :=
  let a : Fopen.Context := ⟨c,e.initial,e.tid,e.input,e.streams.ckpt,e.streams.tok,true,
    e.env,e.heap,e.tp,openKeep c e.above,0⟩
  ⟨a,e.streams,[],.empty rfl,e.phase⟩

/-- Heap, file list and path at the actual tokenizer fopen activation. The raw
    checkpoint descriptor is live, so the next available descriptor is four. -/
structure OpenLayout (e : OpenEnv) (c : Call) : Prop where
  geometry : StdioLayout e.env e.tp c.rsp 1120 e.above
  heap : HeapHere e.env e.heap e.tp (openKeep c e.above) c.mem c.rsp 1120 e.above
  /-- R35 room/auxv at tokenizer fopen. -/
  fileRoom : DataRoom c.mem e.heap (Budget.need allocationBytes)
  literals : OpenLiterals c.mem
  stdio : StdioInv e.streams (FileHeap.owns e.heap) [] e.phase c.mem
  top : 8≤e.above
  align : Nat.mod c.rsp.toNat 16=8
  fs : word c.args 53=e.tp
  df : c.args[22].get 1=0
  files : Spec.Llama2c.FilesAre e.initial e.tid e.input e.streams.ckpt e.streams.tok
  sameFS : c.mem.fileSystem=e.initial.external.fileSystem
  path : Nonempty (OpenEntry.KernelRoom (Fopen.input c) (word c.args 7) true)
  current : c.mem.current=some e.tid
  timer : NoArmedTimer c.mem

theorem openSite {e c} (l : OpenLayout e c) (mode : word c.args 6=readMode)
    (ret : c.Returnable) :
    (Fopen.invariantSpec e.tid).pre (e.context c) c.args c.mem := by
  let a := e.context c
  have kept {x : Range} (h : x∈openStaticKeep) : x∈a.keep :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  have fixed {x : Range} (h : x∈FileHeap.staticRanges) : x∈a.keep :=
    kept (List.mem_append_left _ (List.mem_append_left _ h))
  have globals {x : Range} (h : x∈fdopenGlobals) : x∈a.keep :=
    kept (List.mem_append_left _ (List.mem_append_right _ h))
  have modeEq : OpenEntry.mode c=readMode := mode
  have childAlign : Nat.mod (c.rsp-BitVec.ofNat 64 96).toNat 16=8 := by
    rw [BitVec.toNat_sub]
    apply (Nat.mod_mod_of_dvd _ (by decide : 16∣2^64)).trans
    change HMod.hMod (18446744073709551520+c.rsp.toNat) 16=8
    rw [Nat.add_mod,show HMod.hMod (18446744073709551520:Nat) 16=0 by decide,
      show HMod.hMod c.rsp.toNat 16=8 from l.align]
  have caller : FopenCaller a.toContext 1120 e.above := by
    refine ⟨l.heap.window,Nat.le_refl _,l.top,l.heap,l.geometry.codeEq,l.fs,l.geometry.errnoOut,l.geometry.stackForeign,
      modeEq ▸ l.literals.mode,l.geometry.dataOut (by decide),modeEq ▸ l.geometry.dataOut (by decide : readMode.toNat+10≤dataBase+dataLen),
      ?_,?_,childAlign,l.fileRoom,fun _ hx => Llama2c.ReadCheckpoint.openKeepScratch l.heap.window l.geometry.stackBase hx⟩
    · intro i hi
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr (by omega),rfl⟩
    · intro i hi
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  have statics : FopenStatics a.toContext 1120 e.above := by
    have lim : ∀ r∈fdopenGlobals, r.1.toNat+r.2≤dataBase+dataLen := by decide +kernel
    refine ⟨l.geometry.instructions,fun x hx => l.geometry.dataOut (lim x hx),kept (by decide),?_,
      fun x hx => globals hx,dataForeign l.geometry.data (by decide) (by decide),
      l.stdio.listHead.2,l.stdio.noThreads.2,l.literals.reader,l.stdio.links,l.stdio.needLocks.2,l.stdio.listLock.2⟩
    exact modeEq ▸ kept (by decide : (readMode,10)∈openStaticKeep)
  have data : FopenData a.toContext 1120 e.above := by
    refine ⟨l.geometry.data,Nat.le_trans (by decide) l.geometry.stackBase,?_,fun _ hx => fixed hx⟩
    change (errnoAddr e.tp).toNat+4≤dataBase ∨ dataBase+dataLen≤(errnoAddr e.tp).toNat
    rw [l.geometry.tpEq]; decide
  exact fopenSite a rfl caller statics data rfl ⟨rfl,rfl⟩ l.current ret l.df l.files l.sameFS l.path l.heap.sys.ready l.timer rfl l.stdio

/-- The allocator proof supplies exactly the malloc implementation field of HeapContracts.
    The allocator proof's released free and calloc results construct the remaining fields. -/
theorem fopenContract {tid} (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule)) :
    SatisfiesCalls Img.image "fopen" (Llama2c.ReadCheckpoint.relax (Fopen.invariantSpec tid)) :=
  (Llama2c.ReadCheckpoint.checkpointStdioContracts (heapContracts_of_malloc mallocA) tid).1

end ProvableZdr.Llama2c.BuildTokenizer.Build
