import ProvableZdr.Llama2c.BuildTokenizer.BuildHeaderRefill
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainCaller
import ProvableZdr.Llama2c.Main.Argv.Stack
import ProvableZdr.Llama2c.BuildTokenizer.FileFields

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls BytePieces

/-- From the actual successful fopen reply through the first public fread
    precondition at 0x404424, for every callback and every previous reply. -/
theorem BeforeMainOpen.headerItem {e pages caller c keep v m w o rs x prior}
    (h : BeforeMainOpen e caller c keep v m) (facts : MainFiles e pages e.heap (word v 3) m)
    (history : SafeLog prior) (arg : OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (nz : word o.values 0≠0)
    (test : RegistersKeptBut [19] o.values x)
    (stack : caller.rsp.toNat+56≤AddressSpace.userAddressLimit)
    (buffer : (word o.values 0).toNat+1264≤AddressSpace.userAddressLimit) :
    ∀ args, ReadArgs .header x args o.store →
      File.Item (readCtx .header x args o.store) e.streams.tok 0 0 pages Spec.Llama2c.tokBytes.toList e.initial := by
  have reached := h.opened history arg reply nz test
  obtain ⟨H,file,alloc,errno⟩ := h.openedFile facts arg reply nz
  have same : word x 0=word o.values 0 := congrArg (Value.get 64) (test.get 0 (by decide) (by decide))
  intro args issued
  exact reached.freadItem h.layout (same ▸ file) (same ▸ alloc) errno h.files.tokFile stack (same ▸ buffer) issued

theorem BeforeMainOpen.headerRead {e pages caller c keep v m w o rs x prior}
    (h : BeforeMainOpen e caller c keep v m) (facts : MainFiles e pages e.heap (word v 3) m)
    (history : SafeLog prior) (arg : OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (nz : word o.values 0≠0)
    (test : RegistersKeptBut [19] o.values x)
    (stack : caller.rsp.toNat+56≤AddressSpace.userAddressLimit)
    (buffer : (word o.values 0).toNat+1264≤AddressSpace.userAddressLimit) :
    ∀ args, ReadArgs .header x args o.store →
      Fread.regularSpec.pre (readCtx .header x args o.store) args (readCtx .header x args o.store).mem := by
  intro args issued
  exact ⟨⟨rfl,rfl⟩,(h.headerItem facts history arg reply nz test stack buffer args issued).ready⟩

/-- The real first read stores the 32-bit header 27 in the tokenizer object
    and advances the logical cursor to four. A short reply leaves the FILE
    consumed and drained for the error path. -/
theorem BeforeMainOpen.headerResult {e pages caller c keep v m w o rs x prior}
    (h : BeforeMainOpen e caller c keep v m) (facts : MainFiles e pages e.heap (word v 3) m)
    (history : SafeLog prior) (arg : OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (nz : word o.values 0≠0)
    (test : RegistersKeptBut [19] o.values x)
    (stack : caller.rsp.toNat+56≤AddressSpace.userAddressLimit)
    (buffer : (word o.values 0).toNat+1264≤AddressSpace.userAddressLimit)
    {args next log} (issued : ReadArgs .header x args o.store)
    (post : Fread.regularSpec.post (readCtx .header x args o.store) next log) :
    (word next.values 0=1 →
      memLoad next.store (word x 5+28) 32=27 ∧
      ∃ left, File.Cursor next.store (word x 0) e.streams.tok Spec.Llama2c.tokBytes.toList 4 left) ∧
    (word next.values 0=0 → ExitFile.consumed next.store (word x 0) ∧ ExitFile.drained next.store (word x 0)) := by
  let d := readCtx .header x args o.store
  have item := h.headerItem facts history arg reply nz test stack buffer args issued
  have result := File.result item.room item.ready item.source item.file item.cursor post
  have fp : Fread.fp d=word x 0 := issued.file
  have dst : Fread.dst d=word x 5+28 := issued.dst
  have size : Fread.size d=4 := issued.size
  constructor
  · intro yes
    have full := result.1 yes
    obtain ⟨left,cur,_⟩ := full.cursor
    refine ⟨dst ▸ full.header size,left,?_⟩
    change File.Cursor next.store (Fread.fp d) _ _ (0+(Fread.size d).toNat) _ at cur
    rw [fp,size] at cur; exact cur
  · exact fun no => fp ▸ result.2 no

end ProvableZdr.Llama2c.BuildTokenizer.Build
