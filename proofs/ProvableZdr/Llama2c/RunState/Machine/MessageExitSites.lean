import ProvableZdr.Llama2c.Main.Exit.BlockList
import ProvableZdr.Llama2c.RunState.Machine.NativeShutdown

namespace ProvableZdr.Llama2c.RunState.Machine.MessageExitSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem stateEntry : image.entry "malloc_run_state"=some ⟨Fn.malloc_run_state.fn,place_malloc_run_state⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.malloc_run_state.fn,place_malloc_run_state⟩) (i:=entries.findIdx (fun e => e.fn.name=="malloc_run_state")) rfl

private theorem libcEntry : image.entry "exit"=some ⟨Fn.exit.fn,place_exit⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.exit.fn,place_exit⟩) (i:=entries.findIdx (fun e => e.fn.name=="exit")) rfl

theorem rawEntry : image.entry "_Exit"=some ⟨Fn._Exit.fn,place__Exit⟩ :=
  Image.ofList_entry namesNodup (i:=114) rfl

noncomputable def callExit := checkedSite (b:=23) stateEntry (body:=Fn.malloc_run_state.b23 place_malloc_run_state) rfl
  (by local_instructions Fn.malloc_run_state.b23) (by guarded_ops Fn.malloc_run_state.b23) (by shutdown_decoder)

noncomputable def callRaw := checkedSite (b:=10) libcEntry (body:=Fn.exit.b10 place_exit) rfl
  (by local_instructions Fn.exit.b10) (by guarded_ops Fn.exit.b10) (by shutdown_decoder)

noncomputable def setupRaw := checkedSite (b:=0) rawEntry (body:=Fn._Exit.b0 place__Exit) rfl
  (by unfold Fn._Exit.b0; local_instructions LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.b0)
  (by unfold Fn._Exit.b0; guarded_ops LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.b0)
  (by shutdown_decoder)

end ProvableZdr.Llama2c.RunState.Machine.MessageExitSites
