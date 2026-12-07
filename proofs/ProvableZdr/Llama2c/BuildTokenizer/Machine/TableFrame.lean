import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableSaved
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableLanding
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableTransformer
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Musl.Stdio Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Img Build

/-- Rebuild the builder's caller frame on the physical first RET of either
    table allocation, including its original stack words and every intervening receipt. -/
theorem TablePayment.frame (a : Allocation) (site : a = .table ∨ a = .scores)
    {l entry H₀ ds finish c o rs J pages y stack caller outer}
    (paid : TablePayment l ds finish c o rs J pages)
    (source : TokFrame l entry H₀ ds c.H (atPrefix l ds) 80)
    (initial : TransformerMem l H₀ (atPrefix l entry).external (reg (atPrefix l entry) .rsp+8))
    (retained : ∀ r ∈ H₀.allocs, r ∈ c.H.allocs)
    (env : c.E = heapEnv l) (tp : c.tp = 0x418078)
    (input : c.call.mem = (atPrefix l ds).external) (cur : (atPrefix l ds).external.current = some l.tid)
    (fromCaller : caller.rsp = reg (atPrefix l entry) .rsp+8+968) (sp : c.call.rsp = caller.rsp-1056)
    (top : caller.rsp.toNat+56 ≤ AddressSpace.userAddressLimit)
    (here : Calls.HeapHere c.E c.H c.tp c.keep c.call.mem caller.rsp 32712 56)
    (callerKeep : ∀ r ∈ samplerKeep (atPrefix l entry).external (reg (atPrefix l entry) .rsp+8), r ∈ c.keep)
    (saveKeep : (reg (atPrefix l entry) .rsp-80,1112) ∈ c.keep)
    (modelKeep : (modelBase c.call.mem (reg (atPrefix l entry) .rsp+8),mappingLength) ∈ c.keep)
    (dest : atPrefix l finish = y.machine) (ag : Agrees instrs.lifting y)
    (run : Running y l.tid (block (a.label+1) a.afterBody o.values o.store stack))
    (args : AtScores caller outer o.values 0x418078) (before : BeforeChat (atPrefix l finish).external) :
    TokFrame l entry H₀ finish J (atPrefix l finish) := by
  let S := reg (atPrefix l entry) .rsp
  let base := S+8
  have geom : ReadCheckpoint.StdioLayout c.E c.tp caller.rsp 32712 56 := by rw [env,tp,fromCaller]; exact source.layout
  have prior : TransformerMem l c.H c.call.mem base := input ▸ source.built
  have mainBank : (base,976) ∈ c.keep := callerKeep _ (by simp [samplerKeep,base,S])
  have built := paid.transformer prior mainBank modelKeep
  obtain ⟨n,resident⟩ := (built.owns 9 (by decide)).resolve_left built.classifier
  have nextHeap := mainHeapFromPost geom here paid.post resident
  have caps := tableFrameCovers _ callerKeep
  have smallHeap := tableHeapCovered nextHeap caps
  have kept := tableBytesCovered paid.post.keep caps
  have saveRead : Readable (atPrefix l ds).external (S-80) 1112 := input ▸ here.keepMapped _ saveKeep
  have pos : (caller.rsp-1056).toNat = caller.rsp.toNat-1056 := here.window.at_ (k:=1056) (by decide)
  have saveAt : S-80 = caller.rsp-1056 := by rw [fromCaller]; dsimp [S]; bv_omega
  have saveTop : (S-80).toNat+1112 ≤ AddressSpace.userAddressLimit := by
    rw [saveAt,pos]; have := here.window.low; omega
  obtain ⟨saved,ret⟩ := tableSavedAfter source paid.post input paid.stored.symm saveKeep saveRead saveTop
  have floor : 0x4180ac ≤ (scratchBase c).toNat := by
    have eqn : scratchBase c = caller.rsp-2080 := by
      unfold scratchBase; rw [sp]; change caller.rsp-1056-1024=caller.rsp-2080; bv_omega
    have addr : (caller.rsp-2080).toNat = caller.rsp.toNat-2080 := here.window.at_ (k:=2080) (by decide)
    rw [eqn,addr]
    have low := geom.stackBase
    change 0x419000 ≤ caller.rsp.toNat-32712 at low
    omega
  obtain ⟨shutdown,tid⟩ := tableExitAfter here.inv paid.post geom floor (input ▸ source.shutdown) (input ▸ source.tid)
  obtain ⟨rsp,rbp,fs,df,reentry⟩ := tableLanding a site ag run args fromCaller
  rw [←dest] at rsp rbp fs df reentry
  refine ⟨rsp,rbp,saved,ret,fs,df,?_,source.layout,?_,paid.stored ▸ built,?_,
    source.row.trans paid.walk.prefix,.append (source.walk.extendFinish paid.walk.prefix) paid.walk,
    kernelAfterHeap source.kernel cur here.inv.1 env input paid.stored.symm paid.post,
    reentry,paid.stored ▸ shutdown,paid.stored ▸ tid,fun cold => (Calls.initOfAlloc paid.post.inv resident cold).elim,before⟩
  · rwa [env,tp,fromCaller,paid.stored] at smallHeap
  · rw [input,paid.stored] at kept
    exact fun r hr i hi => (kept r hr i hi).trans (source.kept r hr i hi)
  · exact paid.fresh initial retained source.fresh

end ProvableZdr.Llama2c.BuildTokenizer.Machine
