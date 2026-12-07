import ProvableZdr.Llama2c.Musl.Fmt.Print.DirectiveFields
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringStores

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

theorem directiveLimit {m B p f ap k i base} (h : DirectiveInput m B p f ap k i base) :
    memLoad (dispatched m B ap k i base) (B+128#64) 32=memLoad m (B+128#64) 32 := by
  have fr := h.room
  have skipArg {m'} (value : BitVec 32) (hs : Memory.space m'=Memory.space m) :=
    Region.loadInside (a:=128#64) (r:=32) fr (q:=ap) value h.apAway hs (by decide)
  have skipLink {m'} (hs : Memory.space m'=Memory.space m) :=
    Region.loadInside (a:=128#64) (r:=32) fr (q:=B-8#64) popPC h.linkAway hs (by decide)
  unfold dispatched letterStore fetched poppedMem popLink directiveMem
  scan_simp [fr.skipL,skipArg,skipLink]

theorem stringField {m m' B p bs} (geo : StringGeometry m B p bs) (k : KeptBytes m m' (stringChanges B))
    (a : Nat) {r : Nat} (bounds : a+r/8≤336 ∧ 0<r/8) (safe64 : a+r/8≤64 ∨ 72≤a)
    (safe112 : a+r/8≤112 ∨ 116≤a) (safe136 : a+r/8≤136 ∨ 140≤a) :
    memLoad m' (B+u64 a) r=memLoad m (B+u64 a) r := by
  have fr := geo.framed
  apply k.load (fr.readAt a _ bounds.1 bounds.2).1
  intro w hw
  simp only [stringChanges,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact fr.apartAt a _ 64 8 bounds.1 (by decide) bounds.2 (by decide) safe64
  · exact fr.apartAt a _ 112 4 bounds.1 (by decide) bounds.2 (by decide) safe112
  · exact fr.apartAt a _ 136 4 bounds.1 (by decide) bounds.2 (by decide) safe136
  · exact (fr.apartOut geo.separate.symm a _ bounds.1 bounds.2).symm

theorem awayStringWrites {m B q n} (outer : Apart m q n B 328) (scan : Apart m q n (scanScratch B).1 48) :
    Away m q n (stringWrites B) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl|hw
  · exact outer
  · obtain rfl := List.mem_singleton.mp hw; exact scan

end ProvableZdr.Llama2c.Musl.Fmt.Print
