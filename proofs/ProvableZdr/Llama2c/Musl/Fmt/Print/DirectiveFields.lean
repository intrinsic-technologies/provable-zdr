import ProvableZdr.Llama2c.Musl.Fmt.Print.DirectiveMemory

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

theorem Region.loadInside {m₀ m B N q} (fr : Region m₀ B N) {w r : Nat} {a : BitVec 64}
    (val : BitVec w) (outside : Apart m₀ B N q (w/8)) (hs : Memory.space m=Memory.space m₀)
    (fit : a.toNat+r/8≤N ∧ 0<r/8) :
    memLoad (memStore m q val) (B+a) r=memLoad m (B+a) r := by
  have off := fr.apartOut outside.symm a.toNat (r/8) fit.1 fit.2
  rw [ofNat_toNat64] at off
  exact memLoad_memStore_apart_kernel m val (fr.rdL hs fit).1 (Apart.of_space' hs off.symm)

structure DirectiveFields (m : KernelData) (B f : BitVec 64) (val : BitVec 64) : Prop where
  arg : memLoad m (B+192#64) 64=val
  file : memLoad m (B+144#64) 64=f
  precision : memLoad m (B+136#64) 32=0xffffffff#32
  width : memLoad m (B+96#64) 32=0#32
  widthByte : memLoad m (B+96#64) 8=0#8

theorem directiveFields {m B p f ap k i base} (input : DirectiveInput m B p f ap k i base) :
    DirectiveFields (dispatched m B ap k i base) B f (k.load m (base+u64 (8*i.val))) := by
  have fr := input.room
  have kept := parserWritesMem fr input.stack
  have val := (input.pop.afterWrites kept input.listAway input.regAway input.popAway).2
  have insideArg {m'} (a : BitVec 64) (r : Nat) (v : BitVec 32)
      (hs : Memory.space m'=Memory.space m) (fit : a.toNat+r/8≤336 ∧ 0<r/8) :=
    Region.loadInside (a:=a) (r:=r) fr (q:=ap) v input.apAway hs fit
  have insideLink {m'} (a : BitVec 64) (r : Nat) (v : BitVec 64)
      (hs : Memory.space m'=Memory.space m) (fit : a.toNat+r/8≤336 ∧ 0<r/8) :=
    Region.loadInside (a:=a) (r:=r) fr (q:=B-8#64) v input.linkAway hs fit
  have narrow (m' : KernelData) : memLoad m' (B+96#64) 8=(memLoad m' (B+96#64) 32).setWidth 8 := by
    have eq := extractLsb'_memLoad m' (B+96#64) (n:=32) 0 8 (by decide) (by decide) (by decide)
    have low : ∀ x : BitVec 32, x.extractLsb' 0 8=x.setWidth 8 := by intro x; apply BitVec.eq_of_toNat_eq; simp
    rw [←low]; simpa using eq.symm
  constructor
  all_goals try rw [narrow]
  all_goals unfold dispatched letterStore fetched poppedMem
  all_goals scan_simp [fr.hitL,fr.skipL,val,insideArg,insideLink,popLink,directiveMem,input.file]

end ProvableZdr.Llama2c.Musl.Fmt.Print
