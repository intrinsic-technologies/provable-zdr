import ProvableZdr.Llama2c.Main.Startup.Image
import ProvableZdr.Llama2c.Main.Startup.TlsFrame

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Span LinuxUser.Loader
open LinuxUserPrelude (LoadedWith)
variable {s : KernelState} {c : InitLibcCall} {args : Regs} {m : KernelData}
local notation "raw" => Boot.initialRsp s

private theorem wordsAtTls {input launch tid} (load : LoadedWith Spec.P Img.elfBytes input launch s tid)
    (h : Input s c) (atTls : c.AtInitTls syms args m) :
    memLoad m (syms.tls.libc+16) 64=0 ∧ memLoad m (syms.tls.mainTls+8) 64=0 ∧
    memLoad m (syms.tls.mainTls+16) 64=0 ∧ memLoad m (syms.tls.mainTls+24) 64=0 ∧
    memLoad m (syms.tls.mainTls+32) 64=0 := by
  have zero (a : BitVec 64) (mem : .fixed a.toNat 8∈tlsWords) :
      memLoad m a 64=0 := by
    have z : tlsWords.all (fun x => match x with
      | .fixed a n => decide (0x417318≤a ∧ a+n≤0x419000)
      | _ => false)=true := by decide
    have range := List.all_eq_true.mp z _ mem
    simp only [decide_eq_true_eq] at range
    exact (tlsWordKept h atTls a mem).trans (zeroAtEntry load h a range.1 range.2)
  exact ⟨zero _ (by decide +kernel),zero _ (by decide +kernel),zero _ (by decide +kernel),
    zero _ (by decide +kernel),zero _ (by decide +kernel)⟩

/-- With zero image, length, size and alignment, musl allocates 224 bytes
    inside builtin_tls and installs the descriptor 24 bytes into the block. -/
theorem tlsDescriptor {input launch tid} (load : LoadedWith Spec.P Img.elfBytes input launch s tid)
    (h : Input s c) (atTls : c.AtInitTls syms args m) :
    let t : InitTlsCall := ⟨args,m,c.phdrs⟩
    t.tlsSize syms.tls=224 ∧ t.td syms.tls=0x418078 := by
  let t : InitTlsCall := ⟨args,m,c.phdrs⟩
  obtain ⟨_,z1,_,z3,z4⟩ := wordsAtTls load h atTls
  have ht : t.tls syms.tls=Option.none := noTls h
  change t.tlsSize syms.tls=224 ∧ t.td syms.tls=0x418078
  simp only [InitTlsCall.td,InitTlsCall.tlsSize,InitTlsCall.size,InitTlsCall.align,
    InitTlsCall.image,InitTlsCall.memsz,InitTlsCall.alignIn,ht]
  rw [show t.mem=m from rfl,z1,z3,z4]
  decide +kernel

/-- The actual nested call uses musl's static TLS area on every release launch,
    including after timer expiries in the initializer's prefix. -/
theorem tlsOk {input launch tid} (load : LoadedWith Spec.P Img.elfBytes input launch s tid)
    (tidLimit : tid.val < pidMaxLimit)
    (h : Input s c) (atTls : c.AtInitTls syms args m) :
    let t : InitTlsCall := ⟨args,m,c.phdrs⟩
    InitTlsOk syms.tls Img.code t ∧ ApartAll c.mem (c.kept syms) (t.writes syms.tls) := by
  let t : InitTlsCall := ⟨args,m,c.phdrs⟩
  have ws := tlsWriteSpans h atTls
  have rs := tlsReadSpans h atTls
  have fr := atTls.kept.bytes
  have data := Musl.Stdio.LaunchImage.dataAtLaunch load
  have acc {x : Span} (ok : x.mutable=true) :
      Readable m (atRsp raw x).1 (atRsp raw x).2 ∧ Writable Img.code m (atRsp raw x).1 (atRsp raw x).2 := by
    obtain ⟨rd,wr⟩ := Span.access h data ok
    exact ⟨⟨rd.1,Accessible.of_space' fr.1 rd.2⟩,
      ⟨wr.1,Accessible.of_space' fr.1 wr.2.1,fun a ha => Apart.of_space' fr.1 (wr.2.2 a ha)⟩⟩
  obtain ⟨z0,z1,z2,z3,z4⟩ := wordsAtTls load h atTls
  have ht : t.tls syms.tls=Option.none := noTls h
  have av (k : Nat) (hk : k<AUX_CNT) :
      memLoad m (t.aux+BitVec.ofNat 64 (8*k)) 64=BitVec.ofNat 64 (auxValue c.aux k) := by
    change memLoad m (args[7].get 64+_) 64=_
    rw [atTls.rdi,atTls.aux k hk]; simp [auxArray]
  obtain ⟨a,b,d⟩ := h.tables.headers
  have ph : t.auxPhdr=0x400040 := (av AT_PHDR (by decide)).trans (congrArg (BitVec.ofNat 64) a)
  have ent : t.auxPhent=56 := (av AT_PHENT (by decide)).trans (congrArg (BitVec.ofNat 64) b)
  have num : t.auxPhnum=6 := (av AT_PHNUM (by decide)).trans (congrArg (BitVec.ofNat 64) d)
  have inSaved : ∀ i : Fin Reg.count, i∈([3,5,12,13] : List (Fin Reg.count)) →
      i∈calleeSaved ∧ i∈([3,5,12,13,14,15] : List (Fin Reg.count)) := by decide
  change InitTlsOk syms.tls Img.code t ∧ ApartAll c.mem (c.kept syms) (t.writes syms.tls)
  refine ⟨⟨atTls.df,?_,?_,codeLow,?_,?_,?_,?_,?_,(acc (x:=.fixed 0x417330 8) (by decide)).1,
    ?_,?_,?_,?_,by decide +kernel,?_,?_,atTls.kept.ready (callsAtEntry load h c.mem.backing),?_⟩,?_⟩
  · intro i hi
    change args[i]=⟨64,args[i].get 64⟩
    rw [atTls.saved i (inSaved i hi).1]; exact h.wide i (inSaved i hi).2
  · change ((args[4].get 64)+8).toNat%16=0
    have ali := h.aligned
    have high := h.high
    rw [h.rsp] at ali
    rw [atTls.rsp,frameAddress h]; bv_omega
  · change Readable m (args[4].get 64) 8; rw [atTls.rsp]; exact atTls.ret
  · change (memLoad m (args[4].get 64) 64).toNat<_; rw [atTls.rsp]; exact atTls.retLow
  · change Readable m (args[7].get 64+24) 24
    rw [atTls.rdi,auxAddress h,show raw-352+24=raw-328 by bv_omega]
    exact (acc (x:=.stack 328 24) (by decide)).1
  · change PhdrsAt m t.auxPhdr t.auxPhent c.phdrs
    rw [ph,ent,h.headers.1]; exact headersAtTls h atTls
  · change c.phdrs.length=t.auxPhnum.toNat; rw [h.headers.1,num]; rfl
  · rw [ht]; intro impossible; cases impossible
  · rw [ws]
    rintro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    obtain ⟨rd,wr⟩ := acc (List.all_eq_true.mp (by decide : tlsWrites.all mutable=true) _ hx)
    exact ⟨rd,wr,fun a b _ _ => h.injective.of_space fr.1 a b trivial trivial⟩
  · rw [ws]
    exact (pairwiseApart h (by decide : tlsWrites.all valid=true) (by decide)).imp (Apart.of_space' fr.1)
  · rw [ws,rs]
    exact fun _ hr _ hw => Apart.of_space' fr.1 (listsApart h (by decide : tlsReads.all valid=true)
      (by decide : tlsWrites.all valid=true) (by decide) hr hw)
  · rw [ht]; exact z0
  · change TlsFitsBuiltin syms.tls.builtinTls (t.size syms.tls) (t.align syms.tls) (t.len syms.tls)
    simp only [InitTlsCall.size,InitTlsCall.align,InitTlsCall.len,InitTlsCall.image,InitTlsCall.memsz,
      InitTlsCall.alignIn,ht]
    change TlsFitsBuiltin _ (tlsRound _ _ _) (tlsAlign _) _
    rw [show t.mem=m from rfl,z1,z2,z3,z4]
    decide +kernel
  · intro t' cur
    have launched := (launchFile_task load).1
    obtain ⟨b,eq⟩ := h.memory.eq
    have same : m.current = s.external.current := by
      rw [atTls.kept.current,eq]
    rw [show t.mem = m from rfl, same, launched] at cur
    cases cur
    exact Nat.le_of_lt tidLimit
  · rw [ws,keptSpans h]
    intro a ha w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have eight := List.all_eq_true.mp (by decide : libcKept.all (fun z => match z with
      | .fixed _ n | .stack _ n => n==8)=true) _ hx
    have len : (atRsp raw x).2=8 := by cases x <;> simpa [atRsp] using eight
    rw [←len]
    exact listsApart h (by decide : libcKept.all valid=true) (by decide : tlsWrites.all valid=true)
      (by decide) (List.mem_map_of_mem hx) hw

end ProvableZdr.Llama2c.Main.Startup
