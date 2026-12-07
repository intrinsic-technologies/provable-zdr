import ProvableZdr.Llama2c.Calls.Outer
import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerGeometry
import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame

namespace ProvableZdr.Llama2c.Calls.FopenCaller
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng
open Fopen

private theorem afterTimers {a : Context} {below above prior} (h : FopenCaller a below above)
    (times : TimersExpired (input a.caller) prior) :
    FopenCaller (a.withExpiredTimers prior) below above := by
  obtain ⟨b,eq⟩ := (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).eq
  have init : NoKvm (input a.caller) := by
    change NoKvm (StackWords.save _ _ _)
    rw [eq]
    exact ⟨h.heap.sys.ready.kvm.files,h.heap.sys.ready.kvm.vms⟩
  have vm := expiredNoKvm times init
  have current : Musl.CallsReady (a.withExpiredTimers prior).caller.mem :=
    ⟨h.heap.sys.ready.quiet,⟨vm.files,h.heap.sys.ready.kvm.vms⟩,h.heap.sys.ready.noHandler⟩
  exact {h with
    window := h.window.of_space rfl
    heap := h.heap.same ⟨rfl,rfl,rfl⟩ current rfl
    lit := ⟨h.lit.tableRead,h.lit.tableHead,h.lit.modeRead,h.lit.readMode,h.lit.binary,h.lit.nul⟩}

set_option maxRecDepth 4096 in
theorem timerReady {a : Context} {below above} (h : FopenCaller a below above)
    (statics : FopenStatics a below above) (old : a.old = 0)
    (ret : a.caller.Returnable) (clear : a.caller.args[22].get 1 = 0)
    (resources : Nonempty (OpenEntry.KernelRoom (input a.caller) (word a.caller.args 7) a.token))
    (lookup : ∀ k v, k.fileSystem = a.caller.mem.fileSystem → OpenEntry.Request a.caller v →
      OpenEntry.KernelRoom k (word a.caller.args 7) a.token →
      OpenLookup.Ready k (callArguments v) ∧ OpenLookup.Release k (callArguments v) a.inode) :
    Fopen.TimerReady a := by
  have deep := h.deep
  have room : OpenEntry.Room a.caller := layout h.window a.caller rfl rfl (by omega) h.top h.lit h.table h.str
  refine ⟨room,ret,h.errno,clear,resources,h.heap.sys.ready,lookup,?_⟩
  intro tid e v m inner response saved _ opened child df
  obtain ⟨prior,times,r⟩ := response.geometry
  let b := a.withExpiredTimers prior
  have rebased := afterTimers h times
  have fixed : FopenStatics b below above := {statics with}
  have cur := replyCurrent r
  have keep : Saved b.caller v := {saved with}
  have innerAt : Child b.caller inner (spilled v m) b.token := {child with}
  have geom := rebased.room fixed old cur r keep innerAt
  have roomB : OpenEntry.Room b.caller := layout rebased.window b.caller rfl rfl
    (by omega) rebased.top rebased.lit rebased.table rebased.str
  have outer := rebased.outerWords fixed old roomB cur r keep innerAt
  exact ⟨rebased.fdopenTimerReady cur r keep opened innerAt df geom, {outer with before := {outer.before with}}⟩

end ProvableZdr.Llama2c.Calls.FopenCaller
