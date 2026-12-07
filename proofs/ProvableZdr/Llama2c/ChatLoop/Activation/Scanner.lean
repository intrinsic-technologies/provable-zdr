import ProvableZdr.Llama2c.ChatLoop.Activation.Stack
import ProvableZdr.Llama2c.ChatLoop.Activation.Vocabulary
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Sscanf
import ProvableZdr.Llama2c.Calls.HeapApart

namespace ProvableZdr.Llama2c.ChatLoop.Activation
open X86 X86Proofs LinuxUser LinuxUserProofs Mallocng Musl.Stdio
open Compute.Greedy (Site)
open Llama2c.Calls Decode Loop
set_option maxRecDepth 8000

/-- The selected allocation and the inline byte pairs at the actual greedy
    return. Main built its tokenizer at main RSP+368, then CALL pushed 8. -/
theorem scannerInput {c : Context} {s : Site} {u v prior m H t}
    (storage : Storage c m H) (sample : ForwardSite.Sampled s u v prior)
    (sp : word u 4=Alloc.sp c.caller) (df : u[22].get 1=0)
    (win : WindowAt c.caller m) (foreign : ForeignStack c.caller c.env)
    (high : 0x419000≤(Alloc.sp c.caller).toNat)
    (object : word c.caller.args 6=c.caller.rsp+376)
    (rom : RodataAtLaunch m) (vocab : Vocabulary m H (word c.caller.args 6) t) :
    Decode.Input s v m (word c.caller.args 6) (memLoad m (word c.caller.args 6) 64) := by
  let tok := word c.caller.args 6
  have sid := sample.token
  have stack := sample.stack.trans sp
  have room := scanRoom win stack
  have start : Scan.bottom v=c.caller.rsp-3496 := by
    unfold Scan.bottom; rw [stack]; unfold Alloc.sp Alloc.bottom; bv_omega
  have f : FileHeap.Foreign c.env (Scan.bottom v) 1224 :=
    start ▸ win.foreignAt foreign (k:=3496) (by decide) (by decide)
  have own := vocab.owned _ sid
  have str := vocab.string _ sid
  have separate := alloc_apart storage.heap storage.injective own str.2.1.1 room.low f
  obtain ⟨r,hr,_,beg,_⟩ := storage.heap.1.allocsGroup _ own
  have positive : 0<(t.ptr m (s.index v).toNat).toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 0<BackingStore.pageSize) (storage.heap.1.regionsAboveZero r hr)) beg
  have addr : (Scan.bottom v).toNat=c.caller.rsp.toNat-3496 := by rw [start]; exact win.at_ (k:=3496) (by decide)
  have user := win.high
  change c.caller.rsp.toNat+0≤Memory.userLimit at user
  have objAddr : tok.toNat=c.caller.rsp.toNat+376 := by
    dsimp [tok]; rw [object,BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change c.caller.rsp.toNat+376<2^64; change _≤2^47 at user; omega)
  have objSep : Apart m tok 544 (Scan.bottom v) 1224 := storage.injective.apart vocab.read.1 room.low
    (.inr (by change (Scan.bottom v).toNat+1224≤tok.toNat; have := win.low; change 3704≤_ at this; omega))
  have prompt := promptRoom win
  have subAddr : Prompt.base (Alloc.sp c.caller)+BitVec.ofNat 64 208=Scan.bottom v := by
    unfold Prompt.base Scan.bottom; rw [stack]; bv_omega
  have stat {p : Ptr} {n : Nat} (h : p.toNat+n≤0x418000) : Apart m p n (Scan.bottom v) 1224 :=
    subAddr ▸ prompt.apartOut (staticApart win high h) 208 1224 (by decide) (by decide)
  obtain ⟨literal,table⟩ := Scan.constantsOfImage rom
  rw [vocab.vocab]
  refine ⟨room,stack ▸ storage.format,stack ▸ storage.tokenizer,vocab.read.sub (Nat.le_refl _) (by omega),
    vocab.vocab,(FileHeap.allocationAccess storage.heap vocab.table).1,str,positive,separate,?_,
    literal,stat (by decide +kernel),table,stat (by decide),sample.df ▸ df⟩
  intro x
  obtain ⟨bytes,inside⟩ := vocab.byteAt x
  exact ⟨bytes,(objSep.symm.sub vocab.read.1 inside.1 inside.2).symm⟩

/-- A model store is either above the image or inside a live allocation.
    The heap contract separates live allocations from the foreign ELF range. -/
theorem imageAfterModel {c : Context} {m k H W} (old : Storage c m H)
    (safe : WriteLayout c H W) (fr : KeptBytes m k W) (rom : RodataAtLaunch m)
    (image : FileHeap.Foreign c.env 0x413000 0x2de8) : RodataAtLaunch k := by
  refine ⟨fun p n lo hi => fr.readable (rom.access p n lo hi),?_,old.injective.of_space fr.space⟩
  intro p lo hi
  have low : p.toNat+1≤Memory.userLimit := Nat.le_trans (by omega : p.toNat+1≤0x415de8) (by decide)
  apply Eq.trans (fr.bytes p (by omega) _) (rom.byte p lo hi)
  intro w hw
  obtain ⟨small,out|⟨alloc,member,within⟩⟩ := safe.heap w hw
  · exact old.injective.apart low small (.inl (by change p.toNat+1≤w.1.toNat; have := out.1; omega))
  · apply old.injective.apart low small
    apply Mallocng.NumDisjoint.within (r:=(0x413000,0x2de8)) (s:=alloc) _ within (alloc_foreign old.heap member image).symm
    exact ⟨lo,by change p.toNat+1≤0x415de8; omega⟩

/-- Construct the input from the before-forward state C already receives in
    Loop.Admitted, using the sampled registers and its exact memory frame. -/
theorem sampledInput {c : Context} {s pos fresh u v m k H W t}
    (sel : Selected c s pos fresh u m) (old : Storage c m H)
    (sample : ForwardSite.Sampled s u v m) (fr : KeptBytes m k W) (safe : WriteLayout c H W)
    (win : WindowAt c.caller m) (foreign : ForeignStack c.caller c.env)
    (high : 0x419000≤(Alloc.sp c.caller).toNat) (object : word c.caller.args 6=c.caller.rsp+376)
    (rom : RodataAtLaunch m) (image : FileHeap.Foreign c.env 0x413000 0x2de8)
    (vocab : Vocabulary m H (word c.caller.args 6) t)
    (kept : ∀ r, VocabularyRange m (word c.caller.args 6) t r → ∀ w∈W, NumDisjoint r w) :
    Decode.Input s v k (word c.caller.args 6) (memLoad k (word c.caller.args 6) 64) := by
  have next := (old.afterWrites fr safe).1
  exact scannerInput next sample sel.stack sel.df (win.of_space fr.space) foreign high object
    (imageAfterModel old safe fr rom image)
    (vocab.afterWrites old.heap fr (fun r hr w hw => old.injective.apart
      (vocab.rangeLow old.heap hr) (safe.heap w hw).1 (kept r hr w hw)))

theorem scannerRuns (a : Musl.Fmt.ScanCall) (h : Scan.Checked a) : Scan.Runs a 14200 :=
  h.runs Musl.Fmt.sscanf_within

end ProvableZdr.Llama2c.ChatLoop.Activation
