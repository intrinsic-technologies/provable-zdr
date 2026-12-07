import ProvableZdr.Llama2c.Main.Startup.StaticMemory

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Span
open LinuxUserPrelude (LoadedWith)

variable {s : KernelState} {c : InitLibcCall} {o rs d tid input launch}
variable (load : LoadedWith Spec.P Img.elfBytes input launch s tid) (h : Input s c)
    (init : Initialized s c o rs) (main : MainInput s o d)
include load h init

/-- The actual stores on the two sides of TLS initialization. The final
    nonsecure path writes only its stack return word after TLS. -/
private theorem tlsStores :
    ∃ before after,
      BytesKeptApart c.mem before (libcWrites.map (atRsp (Boot.initialRsp s))) ∧
      BytesKeptApart before after (tlsWrites.map (atRsp (Boot.initialRsp s))) ∧
      BytesKeptApart after o.store [((Boot.initialRsp s)-392,8)] ∧
      memLoad after 0x418078 64 = 0x418078 := by
  obtain ⟨_,_,_,_,_,args,m,tls,_,atTls,post,_,branch⟩ := init.post
  obtain ⟨_,_,tid',last⟩ := branch.resolve_right (fun sec => h.tables.plain sec.1)
  obtain ⟨_,td⟩ := tlsDescriptor load h atTls
  obtain ⟨_,_,_,_,self,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨⟨_,_,kept,_⟩,_⟩⟩ := post
  change memLoad tls.store ((InitTlsCall.mk args m c.phdrs).td syms.tls) 64 = (InitTlsCall.mk args m c.phdrs).td syms.tls at self
  rw [td] at self
  refine ⟨m,tls.store,writeSpans h ▸ atTls.kept.bytes,tlsWriteSpans h atTls ▸
    ⟨kept.space (fun _ => rfl),kept.2⟩,?_,self⟩
  have eq : c.frame-8 = Boot.initialRsp s-392 := by rw [frameAddress h]; bv_omega
  rw [←eq]; exact ⟨last.space (fun _ => rfl),last.2⟩

omit load init in
/-- Read one full image word through one of the three startup footprints. -/
private theorem staticPiece {m n : KernelData} {xs : List Span} (sp : Memory.space m = Memory.space c.mem)
    (piece : BytesKeptApart m n (xs.map (atRsp (Boot.initialRsp s)))) (a : BitVec 64)
    (low : a.toNat+8 ≤ 0x419000) (ok : xs.all Span.valid = true)
    (sep : xs.all (separate (.fixed a.toNat 8)) = true) : memLoad n a 64 = memLoad m a 64 := by
  apply piece.2 _ (by change _≤0x800000000000; omega)
  intro w hw
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
  apply Apart.of_space' sp
  simpa only [atRsp,BitVec.ofNat_toNat,BitVec.setWidth_eq] using Span.apart h
    (show (.fixed a.toNat 8 : Span).valid = true from decide_eq_true low) (List.all_eq_true.mp ok _ hz)
    (List.all_eq_true.mp sep _ hz)

omit load init h in
private theorem slice {m n : KernelData} (a : BitVec 64) (offset bits : Nat) (aligned : bits % 8 = 0)
    (fit : 8*offset+bits ≤ 64) (word : memLoad m a 64 = memLoad n a 64) :
    memLoad m (a+BitVec.ofNat 64 offset) bits = memLoad n (a+BitVec.ofNat 64 offset) bits := by
  have get (k : KernelData) := LinuxUserProofs.VM.extractLsb'_memLoad k a (8*offset) bits
    (by omega) aligned fit (n:=64)
  have eq := get m
  rw [word] at eq
  simpa using eq.symm.trans (get n)

include main

/-- The self pointer and writable errno field required at the allocator boundary. -/
theorem MainInput.errno (foreign : List Range) : Mallocng.ErrnoOk ⟨Img.code,foreign⟩ d.mem 0x418078 := by
  obtain ⟨before,after,pre,tls,last,self⟩ := tlsStores load h init
  have data := Musl.Stdio.LaunchImage.dataAtLaunch load
  have sp := main.space h init
  have acc (a : BitVec 64) (n : Nat) (lo : 0x416000≤a.toNat) (hi : a.toNat+n≤0x419000) :=
    data.access a n lo hi
  have td := acc 0x418078 8 (by decide) (by decide)
  have err := acc (Mallocng.errnoAddr 0x418078) 4 (by decide) (by decide)
  refine ⟨⟨td.1.1,Accessible.of_space' sp td.1.2⟩,?_,⟨err.1.1,Accessible.of_space' sp err.1.2⟩,⟨err.2.1,Accessible.of_space' sp err.2.2.1,fun x hx => Apart.of_space' sp (err.2.2.2 x hx)⟩⟩
  rw [MainInput.afterInit h init main (by decide : (0x418078 : BitVec 64).toNat + 8 ≤ 0x419000)]
  refine (staticPiece h (xs := [.stack 392 8]) (tls.1.trans pre.1) last _ (by decide) (by decide) (by decide)).trans self

/-- Both neighboring libc flag bytes survive. The left and right word reads
    use different bases because TLS sets the byte at __libc and the prologue
    writes the word at __libc+8. -/
theorem MainInput.libcFlags (offset : Nat) (small : offset < 7) :
    memLoad d.mem (0x417361 + BitVec.ofNat 64 offset) 8 =
      memLoad s.external (0x417361 + BitVec.ofNat 64 offset) 8 := by
  obtain ⟨before,after,pre,tls,last,_⟩ := tlsStores load h init
  have a := staticPiece h rfl pre 0x417360 (by decide) (by decide) (by decide)
  have b := staticPiece h pre.1 tls 0x417361 (by decide) (by decide) (by decide)
  have e := staticPiece h (xs := [.stack 392 8]) (tls.1.trans pre.1) last 0x417361 (by decide) (by decide) (by decide)
  have left := slice 0x417360 (offset+1) 8 (by decide) (by omega) a
  have addr : (0x417360 : BitVec 64)+BitVec.ofNat 64 (offset+1)=0x417361+BitVec.ofNat 64 offset := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [addr] at left
  have low : ((0x417361 : BitVec 64) + BitVec.ofNat 64 offset).toNat + 8/8 ≤ 0x419000 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; change (0x417361 + offset % 2^64) % 2^64 + 1 ≤ _
    omega
  exact (MainInput.afterInit h init main low).trans ((slice _ offset 8 (by decide) (by omega) (e.trans b)).trans
    (left.trans (MainInput.beforeInit h low)))

end ProvableZdr.Llama2c.Main.Startup
