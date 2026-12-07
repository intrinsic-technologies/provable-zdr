import ProvableZdr.Llama2c.ReadCheckpoint.RefillKernel
namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng ReadRequest

namespace RefillKernel

theorem expired {m k id pages bytes initial} (h : RefillKernel m id pages bytes initial)
    (times : TimersExpired m k) : RefillKernel k id pages bytes initial := by
  induction times with
  | refl => exact h
  | expire tm hf ht hs _ ih =>
    exact ih ⟨h.sys.expiredKernel tm hf ht hs,h.single,h.tree,h.image.preserve rfl (fun _ _ _ _ => rfl)⟩

theorem afterTimerRead {a o rs id pages bytes initial} (h : RefillKernel a.caller.mem id pages bytes initial)
    (p : ReadFile.timerSpec.post a o rs) (ready : ReadFile.TimerReady a)
    (writes : ∀ w∈ReadFile.footprint a.caller a.buf, Writable code a.caller.mem w.1 w.2) :
    RefillKernel o.store id pages bytes initial := by
  obtain ⟨start,nominal,prior,core,finalTimes,_⟩ := p
  apply expired _ finalTimes
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := core
  have pre := ReadRequest.frame a.caller a.buf
  have atSys := (h.kept pre (fun r hr => writes r (List.mem_append_left _ (List.mem_append_left _ hr)))).expired prior |>.phase inc (inc.current.symm.trans cur)
  have view : Memory.space before.external=Memory.space a.caller.mem :=
    (congrArg (fun sp : Option AddressSpace => sp.getD {}) (inc.memory (inc.current.symm.trans cur)).1).trans ((congrArg (fun sp : Option AddressSpace => sp.getD {}) prior.memory.1).trans pre.space)
  have after : RefillKernel out id pages bytes initial := by
    cases data with
    | error _ => exact atSys
    | copied count mid _ _ _ fr _ _ =>
      have k := atSys.kept fr (fun r hr => by
        have wr := writes r (List.mem_append_left _ (List.mem_append_right _ hr))
        exact ⟨wr.1,Accessible.of_space' view wr.2.1,fun x hx => Apart.of_space' view (wr.2.2 x hx)⟩)
      exact k.offset file.file.entry.openFileId file.file.openFile file.file.targetIsFile _
  have across := ReadFile.Across.of_dataAfter prior inc cur data back
  obtain ⟨_,stores,sub⟩ := actual.writes ready.scratch across
  apply (after.phase back (data.current.trans cur)).kept stores
  intro r hr
  have wr := writes r (List.mem_append_right _ (sub r hr))
  exact ⟨wr.1,Accessible.of_space' across.space wr.2.1,fun x hx => Apart.of_space' across.space (wr.2.2 x hx)⟩

end RefillKernel
end ProvableZdr.Llama2c.ReadCheckpoint
