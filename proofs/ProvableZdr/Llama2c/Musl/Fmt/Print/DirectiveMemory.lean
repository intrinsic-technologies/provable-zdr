import ProvableZdr.Llama2c.Musl.Fmt.Print.DirectiveState
import ProvableZdr.Llama2c.Musl.Fmt.Print.PopMemory
import ProvableZdr.Llama2c.Musl.Fmt.Print.Convert

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

abbrev parserWrites (B : BitVec 64) : List Range := [(B,328),(B-8#64,8)]
abbrev argumentWrites (B ap : BitVec 64) : List Range := parserWrites B ++ [(ap,4)]
abbrev fetched (m : KernelData) (B ap : BitVec 64) (k : ArgKind) (i : Fin 6) (base : BitVec 64) :=
  poppedMem (popLink (directiveMem m B) B) B ap k i base
abbrev dispatched (m : KernelData) (B ap : BitVec 64) (k : ArgKind) (i : Fin 6) (base : BitVec 64) :=
  letterStore (fetched m B ap k i base) B k
def Away (m : KernelData) (p : BitVec 64) (n : Nat) (W : List Range) :=
  ∀ w∈W, Apart m p n w.1 w.2

structure DirectiveInputWith (flag : BitVec 8 → Prop) (m : KernelData) (B p f ap : BitVec 64) (k : ArgKind) (i : Fin 6) (base : BitVec 64) : Prop where
  room : Region m B 336
  stack : Region m (B-8#64) 8
  linkAway : Apart m B 336 (B-8#64) 8
  apAway : Apart m B 336 ap 4
  letterRead : Readable m (p+1#64) 1
  letter : memLoad m (p+1#64) 8=BitVec.ofNat 8 k.char
  letterAway : Away m (p+1#64) 1 (argumentWrites B ap)
  file : memLoad m (B+144#64) 64=f
  nonnull : f≠0
  flagsRead : Readable m f 1
  clear : flag (memLoad m f 8 &&& 32#8)
  fileAway : Away m f 1 (argumentWrites B ap)
  va : memLoad m (B+120#64) 64=ap
  stateRead : Readable m (stateWord k).addr 1
  stateByte : memLoad m (stateWord k).addr 8=BitVec.ofNat 8 k.code
  stateAway : Away m (stateWord k).addr 1 (parserWrites B)
  pop : PopInput m B ap k i base
  listAway : Away m ap 24 (parserWrites B)
  regAway : Away m (base+u64 (8*i.val)) k.width (parserWrites B)
  popAway : Away m k.entry 4 (parserWrites B)
  conversionRead : Readable m (conversionWord k).addr 4
  conversion : memLoad m (conversionWord k).addr 32=(conversionWord k).value
  conversionAway : Away m (conversionWord k).addr 4 (argumentWrites B ap)

abbrev DirectiveInput := DirectiveInputWith (· = 0)

theorem directiveWritesMem {m B} (fr : Region m B 336) :
    KeptBytes m (directiveMem m B) (parserWrites B) := by
  have scratch : Region m B 328 := by simpa using fr.sub 0 328 (by decide) (by decide)
  unfold directiveMem parserWrites
  kept_chain scratch

theorem parserWritesMem {m B} (fr : Region m B 336) (link : Region m (B-8#64) 8) :
    KeptBytes m (popLink (directiveMem m B) B) (parserWrites B) := by
  have scratch : Region m B 328 := by simpa using fr.sub 0 328 (by decide) (by decide)
  have a := directiveWritesMem fr
  have b := scratch.keptStore a (by simp [parserWrites]) 0#64 (a:=112#64) (by decide)
  exact b.extend (KeptBytes.store ..) (by simp [parserWrites]) (Nat.le_refl _) (Nat.le_refl _) link.low

theorem fetchedWritesMem {m B ap k i base} (fr : Region m B 336) (link : Region m (B-8#64) 8) :
    KeptBytes m (fetched m B ap k i base) (argumentWrites B ap) := by
  have a := parserWritesMem fr link
  let q := popLink (directiveMem m B) B
  have b := a.trans (KeptBytes.store q ap (u32 (8*(i.val+1))))
  have scratch : Region m B 328 := by simpa using fr.sub 0 328 (by decide) (by decide)
  exact scratch.keptStore b (by simp [parserWrites]) _ (a:=192#64) (by decide)

theorem dispatchedWritesMem {m B ap k i base} (fr : Region m B 336) (link : Region m (B-8#64) 8) :
    KeptBytes m (dispatched m B ap k i base) (argumentWrites B ap) := by
  have a := fetchedWritesMem (ap:=ap) (k:=k) (i:=i) (base:=base) fr link
  have scratch : Region m B 328 := by simpa using fr.sub 0 328 (by decide) (by decide)
  exact scratch.keptStore a (by simp [argumentWrites,parserWrites]) _ (a:=112#64) (by decide)

end ProvableZdr.Llama2c.Musl.Fmt.Print
