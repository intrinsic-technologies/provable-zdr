import ProvableZdr.Llama2c.Main.Argv.Geometry
import ProvableZdr.Llama2c.Launch.Foreign.Segments
import ProvableZdr.Llama2c.Launch.Startup

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86.UserProcess X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM Spec.Llama2c

theorem codeEnd {x : BitVec 64 × UInt8} (member : x∈Img.code) : x.1.toNat<0x412056 := by
  obtain ⟨sec,inside,atSec⟩ := Prelude.ImageSections.mem_toCodeMap.mp member
  obtain rfl := List.mem_singleton.mp inside
  have size : Img.load1Section.bytes.size=0x11056 := by decide +kernel
  have place := Prelude.ImageSection.contains_of_mem_toCodeMap (by rw [size]; decide) atSec
  rw [size] at place
  exact place.2

/-- For every release launch the advertised 64 KiB window below the initial
    RSP is a readable and writable region physically separate from the code. -/
theorem stackAtLaunch {s tid launch input}
    (h : Launch.Startup elfBytes s tid launch input) :
    let raw := (Machine.ThreadContext.capture s).get .rsp
    0x415de8+65536≤raw.toNat ∧ raw.toNat%16=0 ∧ Musl.Fmt.Region s.external (raw-65536) 65536 := by
  let raw := (Machine.ThreadContext.capture s).get .rsp
  obtain ⟨p,ch,read,possible,load⟩ := h.loaded
  let l := layout p input launch ch
  have static := elf_static read
  have fail := (load_ok load static).1
  have lower := layout_stackPointer_lower p input launch ch possible fail
  change ch.stackTop-13000000≤l.stackPointer at lower
  have top := possible.stackBelow
  have random := possible.stackRange
  simp only [taskSize,Syscalls.Memory.Range.taskSize,AddressSpace.userAddressLimit,BackingStore.pageSize,
    stackRandomPages,pageSize] at top random
  have spTop : l.stackPointer<ch.stackTop := layout_stackPointer_lt p input launch ch possible
  have rawEq : raw=BitVec.ofNat 64 l.stackPointer := by
    unfold raw; rw [load_ok_eq_build load static,build_capture]; rfl
  have nat : raw.toNat=l.stackPointer := by rw [rawEq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have low : 0x41a000+65536≤raw.toNat := by omega
  have base : (raw-65536).toNat=raw.toNat-65536 := by bv_omega
  have room : (raw-65536).toNat+65536≤Memory.userLimit := by unfold Memory.userLimit; omega
  have align : raw.toNat%16=0 := by rw [nat]; change (_/16*16)%16=0; omega
  have img : Memory.space s.external=(Loader.image p input launch ch none).space := by
    rw [load_ok_eq_build load static]; simp only [Memory.space,Linux.build_currentSpace,Option.getD_some]
  obtain ⟨_,_,sp,cur,mapped⟩ := h.stack
  have select : Memory.space s.external=sp := by simp only [Memory.space,cur,Option.getD_some]
  have win (i : Nat) (hi : i<65536) : ∃ mp, (Memory.space s.external).mappingAt? ((raw-65536).toNat+i)=some mp ∧
      mp.pagePermissions.read=true ∧ mp.pagePermissions.write=true := by
    rw [img,base]
    apply Linux.image_stack_rw p input launch ch possible fail
    · apply Nat.le_of_not_lt
      intro out
      obtain ⟨mp,hit,_⟩ := mapped i hi
      change sp.mappingAt? (raw.toNat-65536+i)=some mp at hit
      rw [←select,img,Linux.image_gap_unmapped p input launch ch possible fail 0x419000
        (Launch.Foreign.segmentEnd read ch) _ (by omega) out] at hit
      cases hit
    · change _<ch.stackTop; omega
  have inj := (Mallocng.rodataAtLaunch h.loaded).inj
  change 0x415de8+65536≤raw.toNat ∧ raw.toNat%16=0 ∧ Musl.Fmt.Region s.external (raw-65536) 65536
  refine ⟨by omega,align,⟨room,?_⟩,⟨room,?_,?_⟩,fun x y _ _ => inj x y trivial trivial⟩
  · intro i hi
    obtain ⟨mp,hit,rd,_⟩ := win i hi
    exact ⟨mp,hit,by simp [Machine.Platform.access,AddressSpace.Permissions.allows,rd]⟩
  · intro i hi
    obtain ⟨mp,hit,_,wr⟩ := win i hi
    exact ⟨mp,hit,wr⟩
  · intro x hx
    have bound := codeEnd hx
    exact inj.apart (by unfold Memory.userLimit; omega) room (Or.inl (by change x.1.toNat+1≤(raw-65536).toNat; omega))

/-- Instantiate both parser stack regions from the same 64 KiB reservation.
    The callback needs room for the caller's return word and for atof below
    main's frame. All offsets are checked against the original process RSP. -/
theorem Geometry.ofWindow {c : Call} {raw ptr} (args : LaunchArgs c.mem raw ptr) (vector : base c=raw+8)
    (lits : Literals c.mem) (inj : AllInjective c.mem) (whole : Musl.Fmt.Region c.mem (raw-65536) 65536)
    (high : 0x415de8+65536≤raw.toNat) (bottom : raw.toNat-65536+9640≤c.rsp.toNat)
    (top : c.rsp.toNat+8≤raw.toNat) : Geometry c raw ptr := by
  let lo := raw-65536
  have addr : lo.toNat=raw.toNat-65536 := by unfold lo; bv_omega
  have take (x : BitVec 64) (n : Nat) (pos : 0<n) (start : lo.toNat≤x.toNat) (stop : x.toNat+n≤raw.toNat) :
      Musl.Fmt.Region c.mem x n := by
    let off := x.toNat-lo.toNat
    have eq : lo+BitVec.ofNat 64 off=x := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat whole.low (show off<65536 by unfold off; omega)]
      change lo.toNat+off=x.toNat
      unfold off; omega
    exact eq ▸ whole.sub off n (by unfold off; omega) pos
  refine ⟨args,vector,by omega,by omega,inj,lits,?_,?_⟩
  · apply take _ _ (by decide) <;> unfold sp <;> bv_omega
  · apply take _ _ (by decide) <;> unfold sp <;> bv_omega

end ProvableZdr.Llama2c.Main.Argv
