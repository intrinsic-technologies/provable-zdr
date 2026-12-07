import ProvableZdr.Gate.Proof.EngineProjection.MatchedReply
import ProvableZdr.Gate.Contracts.Launch.SelectedLoader
import ProvableZdr.Gate.Contracts.Launch.ChildBridge

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection

/-- The image lookup in the launch view is the lookup of the actual joint child.
The standalone loader resolves the fixed executable name in the deployment root. -/
theorem launchImage {b req weights run loaded joint}
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some joint) :
    childExecutable joint run.tid = some 4 := by
  obtain ⟨_,stand,seen⟩ := launch
  rw [started] at seen
  obtain ⟨projected,project,view,_⟩ := seen
  obtain ⟨_,jt,st,ja,sa,jp,sp,jrow,srow,_,_,_,_,js,ss,exe,_⟩ := view
  obtain ⟨program,choice,read,_,boot⟩ := stand.loaded
  -- lean-x86: the engine ELF is static, so the loader opens no interpreter.
  rw [VM.load_ok_eq_build boot (LinuxLemmas.engineElf_static _ read)] at srow ss
  obtain ⟨t,p,atT,sid,_⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.Layout
    ProvableZdr.Gate.Proof.built_resources) program _ _ choice run.tid
  cases Option.some.inj (srow.symm.trans atT)
  rw [sid,VM.build_space] at ss
  cases Option.some.inj ss
  let body := weights.toList.drop Llama2c.hdrLen
  let sys := (promptField req 0).toList
  let user := (promptField req 512).toList
  let l := Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) body) sys user b.nrOpen
  have resolved : l.inherited.fileSystem.resolve l.inherited.fsContext l.credentials Llama2c.input.execfn .follow =
      .found 4 (Spec.Gate.metadata .regular 0o555) :=
    (privconst% ProvableZdr.Gate.Contracts.Launch.SelectedLoader ProvableZdr.Gate.Proof.engine_inode)
      gateElf b.minor b.limits body sys user
  change ja.executable = (match l.inherited.fileSystem.resolve l.inherited.fsContext l.credentials
    Llama2c.input.execfn .follow with
    | .found file md => if md.kind == .regular then some file else none
    | _ => none) at exe
  rw [resolved] at exe
  unfold projectStart at project
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at project
  obtain ⟨_,_,task,found,proc,_,a,space,tab,_,fs,_,reader,_,rfl⟩ := project
  let c : ChildKernel.Child := ⟨run.tid,task,proc,a,tab,fs⟩
  change (c.kernel joint.external pid1.toProcessId reader.1 run.source run.sink).task? run.tid = some jt at jrow
  rw [ChildBridge.task?_kernel,ite_eq_left (rfl : c.tid = run.tid)] at jrow
  rw [← Option.some.inj jrow] at js
  change ((∅ : Std.TreeMap AddressSpaceId AddressSpace).insert ⟨0⟩ a).get? ⟨0⟩ = some ja at js
  simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert_self,Option.some.injEq] at js
  simp only [childExecutable,found,space,Option.bind_some,js]
  exact exe

end ProvableZdr.Gate.Proof.EngineProjectionCases
