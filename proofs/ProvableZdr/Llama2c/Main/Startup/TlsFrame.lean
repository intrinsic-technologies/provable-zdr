import ProvableZdr.Llama2c.Main.Startup.LibcFrame

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Span
variable {s : KernelState} {c : InitLibcCall} {args : Regs} {m : KernelData}
local notation "raw" => Boot.initialRsp s
local notation "t" => (InitTlsCall.mk args m c.phdrs)

theorem tlsRsp (h : Input s c) (atTls : c.AtInitTls syms args m) : (t).rsp=raw-392 := by
  change args[4].get 64=_
  rw [atTls.rsp,frameAddress h]; bv_omega

theorem noTls (h : Input s c) : (t).tls syms.tls=none := by
  unfold InitTlsCall.tls InitTlsCall.scan
  rw [h.headers.1,scanHeaders]

theorem tlsWriteSpans (h : Input s c) (atTls : c.AtInitTls syms args m) :
    (t).writes syms.tls=tlsWrites.map (atRsp raw) := by
  rw [InitTlsCall.writes,tlsRsp h atTls,show raw-392-80=raw-472 by bv_omega]; rfl

theorem tlsReadSpans (h : Input s c) (atTls : c.AtInitTls syms args m) :
    (t).reads syms.tls=tlsReads.map (atRsp raw) := by
  have aux : (t).aux=raw-352 := atTls.rdi.trans (auxAddress h)
  rw [InitTlsCall.reads,tlsRsp h atTls,aux,noTls h]
  change (_ :: (raw-352+24,24) :: _)++_ = _
  rw [show raw-352+24=raw-328 by bv_omega,h.headers.1]; rfl

theorem tlsWordKept (h : Input s c) (atTls : c.AtInitTls syms args m) (a : BitVec 64)
    (mem : .fixed a.toNat 8∈tlsWords) : memLoad m a 64=memLoad c.mem a 64 := by
  have valid := List.all_eq_true.mp (by decide : tlsWords.all valid=true) _ mem
  have top := h.tables.range
  have below := Span.below h valid
  simp only [atRsp,BitVec.ofNat_toNat,BitVec.setWidth_eq] at below
  refine atTls.kept.bytes.2 a (by omega) ?_
  intro w hw
  rw [writeSpans h] at hw
  have member : (a,8)∈tlsWords.map (atRsp raw) :=
    List.mem_map.mpr ⟨_,mem,by simp [atRsp]⟩
  exact listsApart h (by decide : tlsWords.all Span.valid=true) (by decide : libcWrites.all Span.valid=true)
    (by decide) member hw

theorem headersAtTls (h : Input s c) (atTls : c.AtInitTls syms args m) : PhdrsAt m 0x400040 56 phdrs := by
  have fr := atTls.kept.bytes
  have hdr := h.headers.2
  have top := h.tables.range
  have bottom := h.high
  have word (a : BitVec 64) (lo : 0x400000≤a.toNat) (hi : a.toNat+8≤0x400190) :
      memLoad m a 64=memLoad c.mem a 64 := by
    refine fr.2 a ((hdr.read a 8 lo hi).1) ?_
    intro w hw
    rw [writeSpans h] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    have bounds : 0x400190≤(atRsp raw x).1.toNat := by
      have check : libcWrites.all (fun z => match z with
        | .fixed b n => decide (0x400190≤b ∧ b+n≤0x419000)
        | .stack d _ => decide (d≤4096))=true := by decide
      have fact := List.all_eq_true.mp check _ hx
      cases x with
      | fixed b n =>
        simp only [decide_eq_true_eq] at fact
        change _≤b%2^64; rw [Nat.mod_eq_of_lt (by omega)]; exact fact.1
      | stack d n =>
        simp only [decide_eq_true_eq] at fact
        change _≤(raw-BitVec.ofNat 64 d).toNat
        rw [stackNat (by omega)]; omega
    have low := Span.below h (List.all_eq_true.mp (by decide : libcWrites.all valid=true) _ hx)
    exact h.injective.apart ((hdr.read _ _ lo hi).1) (by omega) (.inl (show a.toNat+8≤(atRsp raw x).1.toNat by omega))
  intro i hi
  let p := phdrs[i]
  obtain ⟨addr,rd,ty,v,fs,ms,al⟩ := hdr.phdrsAt i hi
  have bounds : phdrs.all (fun q => decide (0x400000≤q.addr.toNat ∧ q.addr.toNat+56≤0x400190))=true := by decide
  have pass := List.all_eq_true.mp bounds p (List.getElem_mem hi)
  obtain ⟨lo,up⟩ := of_decide_eq_true pass
  change 0x400000≤p.addr.toNat at lo
  change p.addr.toNat+56≤0x400190 at up
  change Readable c.mem p.addr 56 at rd
  have field (d : Nat) (hd : d+8≤56) : memLoad m (p.addr+BitVec.ofNat 64 d) 64=memLoad c.mem (p.addr+BitVec.ofNat 64 d) 64 := word (p.addr+BitVec.ofNat 64 d)
    (by have := toNat_add_ofNat rd.1 (show d<56 by omega); omega)
    (by have e := toNat_add_ofNat rd.1 (show d<56 by omega); omega)
  refine ⟨addr,⟨rd.1,Accessible.of_space' fr.1 rd.2⟩,?_,(field 16 (by decide)).trans v,
    (field 32 (by decide)).trans fs,(field 40 (by decide)).trans ms,(field 48 (by decide)).trans al⟩
  have narrow (k : KernelData) := LinuxUserProofs.VM.extractLsb'_memLoad k p.addr 0 32
    (by decide) (by decide) (by decide) (n:=64)
  have e := narrow m
  rw [word p.addr lo (by omega)] at e
  exact (by simpa using e.symm.trans ((narrow c.mem).trans (by simpa using ty)))

end ProvableZdr.Llama2c.Main.Startup
