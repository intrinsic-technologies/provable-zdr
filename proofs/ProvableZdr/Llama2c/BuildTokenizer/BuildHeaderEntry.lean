import ProvableZdr.Llama2c.BuildTokenizer.BuildMainOpenedCaller
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordReturn

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng BytePieces
set_option maxRecDepth 6000

theorem BeforeMainOpen.headerGuard {e pages caller c keep v m w o rs x prior args}
    (h : BeforeMainOpen e caller c keep v m) (facts : MainFiles e pages e.heap (word v 3) m)
    (history : SafeLog prior) (arg : OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (nz : word o.values 0≠0)
    (test : RegistersKeptBut [19] o.values x)
    (stack : caller.rsp.toNat+56≤AddressSpace.userAddressLimit)
    (buffer : (word o.values 0).toNat+1264≤AddressSpace.userAddressLimit) (issued : ReadArgs .header x args o.store) :
    ∃ H, H.allocs=(word x 0,allocationBytes)::e.heap.allocs ∧
      EnteredItem e pages H caller (readCtx .header x args o.store) (recordKeep caller) 0 0 ∧
      ((∃ r, Budget.CallCharge (some allocationBytes) r e.heap H) ∧ H.dataBase=e.heap.dataBase) := by
  let d := readCtx .header x args o.store
  have reached := h.opened history arg reply nz test
  obtain ⟨H,file,heap,allocs,alloc,charge⟩ := h.openedCaller facts history arg reply nz test
  have same : word x 0=word o.values 0 := congrArg (Value.get 64) (test.get 0 (by decide) (by decide))
  have fp : Fread.fp d=word x 0 := issued.file
  have fs : word d.args 53=e.tp := (congrArg Prod.fst issued.controls).trans reached.regs.fs
  have guard : slot x=caller.rsp-1056 := by unfold slot; rw [reached.regs.stack]; bv_omega
  have sp : d.rsp=caller.rsp-1056 := issued.stack.trans guard
  have fr : KeptBytes o.store d.mem [(slot x,8)] := KeptBytes.store _ _ Field.header.pc
  have local_ (y : Range) (hy : y∈[(slot x,8)]) : InWindow caller.rsp 32712 0 y := by
    obtain rfl := List.mem_singleton.mp hy; exact ⟨1056,by decide,by change 8≤1056+0; decide,guard⟩
  have here := heap.kept fr (fun y hy => by
    obtain ⟨k,lo,fit,at_⟩ := local_ y hy; exact ⟨k,lo,by omega,at_⟩)
  have atGuard := file.afterStack h.layout heap.inv heap.sys heap.window fr local_
  obtain ⟨geo,win⟩ := mainNestedWindow (d:=d) sp h.layout here.window (by decide : 1056+2208≤32712)
  obtain ⟨room,_,ret,df,_⟩ := reached.readRoom h.layout file alloc issued
  have item := reached.freadItem h.layout file alloc heap.errno h.files.tokFile stack (same ▸ buffer) issued
  have dst : Fread.dst d=caller.rsp-572 := by change word args 7=_; rw [issued.dst]; change word x 5+28=_; rw [reached.regs.object]; bv_omega
  have sz : Fread.size d=4 := issued.size
  exact ⟨H,allocs,⟨⟨here,fp ▸ atGuard,geo,win,ret,fs,df,sp⟩,room,here.windowSafe
    ⟨572,by decide,by rw [sz]; change 4≤572+56; decide,dst⟩,item⟩,charge⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
