import ProvableZdr.Llama2c.Main.Startup.StaticTls

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
set_option maxHeartbeats 1000000

/-- Slice a preserved eight-byte word at the address musl actually reads. -/
theorem shutdownWordPart {m k : KernelData} (p : BitVec 64) (off bits : Nat) (aligned : bits%8=0)
    (fits : 8*off+bits≤64) (same : memLoad m p 64=memLoad k p 64) :
    memLoad m (p+BitVec.ofNat 64 off) bits=memLoad k (p+BitVec.ofNat 64 off) bits := by
  have part (x : KernelData) := LinuxUserProofs.VM.extractLsb'_memLoad x p (8*off) bits (by omega) aligned fits (n:=64)
  have left := part m
  rw [same] at left
  simpa using left.symm.trans (part k)

private theorem timersCurrent {m k : KernelData} (times : TimersExpired m k) : k.current=m.current := by
  induction times with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

/-- The initialized positive TID at FS+48 reaches physical main. The last
    libc return push and every constructor store are disjoint from its word. -/
theorem MainInput.shutdownTid {s c o rs d tid input launch}
    (load : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid)
    (h : Input s c) (init : Initialized s c o rs) (main : MainInput s o d) :
    memLoad d.mem 0x4180a8 32=BitVec.ofNat 32 tid.val := by
  obtain ⟨_,_,_,_,_,args,m,tls,_,atTls,post,_,branch⟩ := init.post
  obtain ⟨_,_,_,last⟩ := branch.resolve_right (fun sec => h.tables.plain sec.1)
  obtain ⟨_,td⟩ := tlsDescriptor load h atTls
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨⟨t,cur,kept,word⟩,_⟩⟩ := post
  have current : m.current=some tid := by
    obtain ⟨_,⟨⟨_,rfl⟩,_⟩,times⟩ := atTls.kept
    obtain ⟨_,eq⟩ := h.memory.eq
    obtain ⟨_,_,read,_,success⟩ := load
    have first : s.external.current=some tid := by
      rw [load_ok_eq_build success (elf_static read),build_current]
    exact (timersCurrent times).trans (eq ▸ first)
  cases Option.some.inj (cur.symm.trans current)
  change memLoad tls.store ((InitTlsCall.mk args m c.phdrs).td syms.tls+0x30) 32=_ at word
  rw [td] at word
  have view := (kept.space (fun _ => rfl)).trans atTls.kept.bytes.1
  have whole : memLoad o.store 0x4180a4 64=memLoad tls.store 0x4180a4 64 := by
    apply last.2 _ (by decide)
    intro w member
    obtain rfl := List.mem_singleton.mp member
    rw [frameAddress h,show Boot.initialRsp s-384-8=Boot.initialRsp s-392 by bv_omega]
    apply Apart.of_space' view
    exact Span.apart h (x:=.fixed 0x4180a4 8) (y:=.stack 392 8) (by decide) (by decide) (by decide)
  exact (MainInput.afterInit h init main (by decide : (0x4180a8 : BitVec 64).toNat+32/8≤0x419000)).trans
    ((shutdownWordPart 0x4180a4 4 32 (by decide) (by decide) whole).trans word)

end ProvableZdr.Llama2c.Main.Startup
