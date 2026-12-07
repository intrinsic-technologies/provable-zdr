import ProvableZdr.Llama2c.Musl.Fmt.Print.ScanFrame

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Img Scan

theorem stringAfterWrites {m m' p bs W} (s : ProvableZdr.Llama2c.CString m p bs) (k : KeptBytes m m' W)
    (away : ∀ w∈W, Apart m p (bs.length+1) w.1 w.2) : ProvableZdr.Llama2c.CString m' p bs := by
  refine ⟨s.1,k.readable s.2.1,?_⟩
  intro i hi
  have bound : i<bs.length+1 := by simpa using hi
  have addr := toNat_add_ofNat s.2.1.1 bound
  refine (k.load (n:=8) (by have := s.2.1.1; change _+1≤_; omega) ?_).trans (s.2.2 i hi)
  intro w hw
  apply Apart.symm; apply (away w hw).symm.sub s.2.1.1 <;> omega

structure StringGeometry (m : KernelData) (B p : BitVec 64) (bs : List UInt8) : Prop where
  scratch : Region m (scanScratch B).1 48
  framed : Region m B 336
  separate : Apart m B 336 (scanScratch B).1 48
  nonnull : p≠0#64
  text : ProvableZdr.Llama2c.CString m p bs
  fits : bs.length<intMax
  frameAway : Apart m p (bs.length+1) B 328
  scanAway : Apart m p (bs.length+1) (scanScratch B).1 48

abbrev stringWrites (B : BitVec 64) : List Range := [(B,328),scanScratch B]

theorem stringLinkFoot {m B p bs} (geo : StringGeometry m B p bs) (n : Nat) :
    KeptBytes m (stringLink m B n) (stringWrites B) := by
  let fr := geo.framed
  have scratch : Region m B 328 := by simpa using fr.sub 0 328 (by decide) (by decide)
  have k := (scratch.keptStore (KeptBytes.refl m (stringWrites B)) (by simp [stringWrites]) (u32 n)
    (a:=112#64) (by decide))
  have b := scratch.keptStore k (by simp [stringWrites]) 0#32 (a:=136#64) (by decide)
  have addr : B-8#64=(scanScratch B).1+40#64 := by unfold scanScratch; bv_omega
  unfold stringLink; rw [addr]
  exact geo.scratch.keptStore b (by simp [stringWrites]) _ (a:=40#64) (by decide)

theorem StringGeometry.afterWrites {m m' B p bs W} (geo : StringGeometry m B p bs) (k : KeptBytes m m' W)
    (away : ∀ w∈W, Apart m p (bs.length+1) w.1 w.2) : StringGeometry m' B p bs :=
  ⟨geo.scratch.ofSpace k.space,geo.framed.ofSpace k.space,Apart.of_space' k.space geo.separate,geo.nonnull,
    stringAfterWrites geo.text k away,geo.fits,Apart.of_space' k.space geo.frameAway,Apart.of_space' k.space geo.scanAway⟩

theorem StringGeometry.localAway {m B p bs} (geo : StringGeometry m B p bs) :
    ∀ w∈stringWrites B, Apart m p (bs.length+1) w.1 w.2 := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact geo.frameAway
  · obtain rfl := List.mem_singleton.mp hw; exact geo.scanAway

theorem stringInput {m B p bs} (aligned : AlignedRead) (geo : StringGeometry m B p bs) :
    StringInput m B p bs := by
  have pos : 0<p.toNat := by
    by_cases z : p.toNat=0
    · exact False.elim (geo.nonnull (BitVec.eq_of_toNat_eq z))
    · omega
  refine ⟨stringPiece aligned pos geo.text,geo.fits,?_,?_⟩
  · intro c mem sp
    exact strnlenRoom (mem ▸ geo.scratch) sp
  · intro j _
    rw [scanOffset B j]
    apply geo.scratch.apartOut geo.scanAway _ 8 (by omega) (by decide)

end ProvableZdr.Llama2c.Musl.Fmt.Print
