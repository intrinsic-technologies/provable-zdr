import ProvableZdr.Llama2c.ReadCheckpoint.FirstReady

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- The transformer config occupies 28 writable bytes in the outer stack
window. RSI names it at reader entry and R12 carries it during fread. -/
structure ConfigRoom (c : Call) (ptr : Ptr) (above : Nat) : Prop where
  lower : c.rsp.toNat+8≤ptr.toNat
  upper : ptr.toNat+28≤c.rsp.toNat+above
  write : Writable code c.mem ptr 28

theorem AtEntry.firstConfig {c initial entryTid body s E H tp above phase tid d prior}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (stack : Window c.mem c.rsp 2304 above)
    (foreign : FileHeap.Foreign E (c.rsp-BitVec.ofNat 64 2304) (2304+above))
    (cfg : ConfigRoom c (word c.args 6) above)
    (site : FirstSite (OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid) d prior) :
    ConfigRoom d (word d.args 12) (above+96) := by
  obtain ⟨v,m,w,args,opened,nz,test,move,rfl⟩ := site
  let d := firstCall w args m
  let ptr := word c.args 6
  have lo : c.rsp.toNat+8≤ptr.toNat := cfg.lower
  have hi : ptr.toNat+28≤c.rsp.toNat+above := cfg.upper
  have sub : Within (ptr,28) (windowRange c.rsp 2304 above) := by
    change (c.rsp-BitVec.ofNat 64 2304).toNat≤ptr.toNat ∧ ptr.toNat+28≤(c.rsp-BitVec.ofNat 64 2304).toNat+(2304+above)
    rw [stack.base]; have := stack.low; omega
  have survived := entry.openedWritable opened nz stack foreign sub cfg.write
  have fr : KeptBytes m d.mem [(slot w,8)] := KeptBytes.store ..
  have sp : d.rsp=c.rsp-96 := move.2.2.2.2.2.1.trans (opened.stackAfterTest test).2
  have spn : d.rsp.toNat=c.rsp.toNat-96 := sp ▸ stack.at_ (k:=96) (by decide)
  have cfgReg : word d.args 12=ptr := by
    change word args 12=_
    have eq : word v 12=word (atFopen c).args 12 := opened.1.1.2.2.2.2.1
    exact (congrArg (X86Proofs.Lift.Value.get 64) ((move.2.2.2.2.2.2.get 12 (by decide) (by decide)).trans
      (test.get 12 (by decide) (by decide)))).trans eq
  change ConfigRoom d (word d.args 12) (above+96)
  constructor
  · rw [cfgReg,spn]; omega
  · rw [cfgReg,spn]; have := stack.low; omega
  · rw [cfgReg]; exact fr.writable survived

/-- R12 and the config allocation survive the whole first fread, both
reader comparisons and the entry push of the real version fread. -/
theorem VersionSite.config {before above initial inode pages body d prior}
    (site : VersionSite (FirstWord before above initial inode pages body) d prior)
    (initialRoom : ∀ e rs, FirstSite before e rs → ConfigRoom e (word e.args 12) above) :
    ConfigRoom d (word d.args 12) above := by
  obtain ⟨v,m,w,x,args,⟨c,log,suffix,⟨_,origin⟩,it,_,post⟩,ok,test,again_,move,rfl⟩ := site
  let d := laterCall 0x401fde x args m
  have cfg := initialRoom c log origin
  have regs := HeaderRegs.tests test again_ (by decide)
  have sp : d.rsp=c.rsp := move.2.2.2.2.1.trans (it.returnSlot post ok regs).1
  have save : word v 12=word c.args 12 := post.1.2.2.2.2.1
  have r12 : word d.args 12=word c.args 12 :=
    (congrArg (X86Proofs.Lift.Value.get 64) ((move.2.2.2.2.2.get 12 (by decide) (by decide)).trans
      ((again_.get 12 (by decide) (by decide)).trans (test.get 12 (by decide) (by decide))))).trans save
  have fr : KeptBytes m d.mem [(slot x,8)] := KeptBytes.store ..
  have view := fr.space.trans (it.completed post ok).1.view
  change ConfigRoom d (word d.args 12) above
  rw [r12]
  exact ⟨sp ▸ cfg.lower,sp ▸ cfg.upper,Musl.Stdio.Exit.writableOfSpace view cfg.write⟩

end ProvableZdr.Llama2c.ReadCheckpoint
