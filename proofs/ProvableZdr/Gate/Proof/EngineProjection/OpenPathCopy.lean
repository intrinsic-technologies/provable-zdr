import ProvableZdr.Gate.Proof.EngineProjection.OpenRetryPacket

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.EngineOpen
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.KernelStop

private theorem nulAtTwo {sp : AddressSpace} {back : BackingStore} {a : Nat} {name : UInt8}
    (nz : name ≠ 0) (path : (sp.readPrefix back .read a 3).bytes = [47,name,0]) :
    (sp.readPrefix back .read a pathMax).bytes.idxOf? 0 = some 2 := by
  let bs := (sp.readPrefix back .read a pathMax).bytes
  have head : bs.take 3 = [47,name,0] := (VM.readPrefix_take sp back .read 3 pathMax a (by decide)).symm.trans path
  have split : bs = [47,name,0] ++ bs.drop 3 := head ▸ (List.take_append_drop 3 bs).symm
  change bs.idxOf? 0 = _
  rw [split]
  simp [List.idxOf?_cons,nz]

/-- Both allowed paths end at byte two. The kernel therefore checks stack growth
for the containing eight-byte word and never probes a file page after the NUL. -/
theorem pathCopy {s : KernelState} {path : BitVec 64} (valid : Llama2c.OpenPathOk s path) :
    ReadStep s.external (checkUserString path.toNat pathMax) := by
  obtain ⟨sp,vm,literal⟩ := valid
  obtain ⟨task,row,space⟩ := Option.bind_eq_some_iff.mp vm
  have nul : (sp.readPrefix s.external.backing .read path.toNat pathMax).bytes.idxOf? 0 = some 2 := by
    rcases literal with file | tok
    · exact nulAtTwo (name := 109) (by decide) (file.trans (by decide +kernel))
    · exact nulAtTwo (name := 116) (by decide) (tok.trans (by decide +kernel))
  intro c kernel scope
  have h := ReadStep.stackGrowth (k := s.external) task .read path.toNat 8 c kernel scope
  simpa only [checkUserString,StateT.run_bind,StateT.run_get,pure_bind,kernel,row,space,nul,
    show 8 * (2 / 8 + 1) ≤ pathMax by decide,ite_true] using h

end ProvableZdr.Gate.Proof.EngineProjectionCases.EngineOpen
