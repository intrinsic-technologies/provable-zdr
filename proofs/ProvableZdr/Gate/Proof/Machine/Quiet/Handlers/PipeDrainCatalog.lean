import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteAppend
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeReadObservation

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeReadDrain
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.KfFields Sub.CatalogFrames ReadTail
open SinkDispatch (KeepB)

def Survives (k u : KernelData) : Prop :=
  ∀ id, pbytes k id ≠ [] → u.pipe? id ≠ none → pbytes u id ≠ []

private theorem of_kept {k u : KernelData} (keep : ∀ id, KeepB id k u) : Survives k u := by
  intro id nonempty live
  rcases keep id with same | gone
  · change pbytes u id = pbytes k id at same
    rwa [same]
  · exact (live gone).elim

theorem of_sub {k u : KernelData} (sub : PipesSub k u) : Survives k u := by
  apply of_kept
  intro id
  apply SinkDispatch.KeepB.of_sub
  intro j p row
  simp only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?] at row ⊢
  exact sub j p row

theorem of_appends {k u : KernelData} (appends : PipeWriteQueue.Appends k u) : Survives k u := by
  intro id nonempty _ empty
  obtain ⟨suffix, eq⟩ := appends id
  rw [empty] at eq
  exact nonempty (List.append_eq_nil_iff.mp eq).1

private def Row (nr : BitVec 64) : Prop :=
  ∀ {s : KernelState} {raw answers cpu r}, MachineInv s → PipeBuffersValid s.external →
    Syscalls.execute s.external nr raw answers cpu = .ok r → Survives s.external r.kernel

private theorem fixed {nr : BitVec 64} (eq : (Quiet.footprint nr.toNat).pipes = false)
    (pending : nr.toNat ∉ pipesPending) : Row nr :=
  fun _ _ done => of_kept fun _ => SinkDispatch.kept_row eq pending done

local instance : Pre PipesSub := ⟨PipesSub.refl, fun ab bc => ab.trans bc⟩

private theorem sub_dispatch {nr handler} (which : catalog.lookup nr = some handler)
    (row : ∀ raw, Walk.Act PipesSub (handler raw)) : Row nr := by
  intro s raw answers cpu r mi valid ran
  apply of_kept
  intro id
  apply SinkDispatch.dispatch_keep which _ ran
  intro last out body
  apply SinkDispatch.KeepB.of_sub
  intro j p present
  simp only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?] at present ⊢
  exact row raw body j p present

private theorem grow_sub {k u : KernelData} (eq : PipesEq k u) : PipesSub k u := by
  intro j p found
  simpa only [show u.pipes = k.pipes from eq] using found

private theorem dupRow : Row 33 := by
  apply sub_dispatch rfl
  intro raw
  apply Sub.CatalogFrames.act_returning
  intro ctx last val ran
  rcases Installs.dup2_run _ ran with eq | ⟨_, _, _, _, _, _, eq | ⟨_, _, rel⟩⟩
  · exact grow_sub (congrArg KernelData.pipes eq)
  · rw [eq]; exact PipesSub.refl _
  · have sub := PipesSub.releaseOpenFileChecked rel
    exact sub

private theorem execRow : Row 59 := sub_dispatch rfl fun raw =>
  Sub.CatalogFrames.act_growing (R := PipesSub) (fun _ _ _ _ _ _ => grow_sub (PipesEq.grow ..)) (ExecRows.execveExecute raw)

private theorem exitRow : Row 231 := sub_dispatch rfl fun raw =>
  Sub.CatalogFrames.act_growing (R := PipesSub) (fun _ _ _ _ _ _ => grow_sub (PipesEq.grow ..))
    (fun {c _ _} ran => PipeExit.Rows.group c.kernel _ (PipesSub.refl _) ran)

private theorem openRow : Row 2 := by
  intro s raw answers cpu r mi valid ran
  apply of_kept
  intro id
  apply SinkDispatch.dispatch_keep (rfl : catalog.lookup 2 = some _) _ ran
  intro last out run
  obtain ⟨_, inner, _⟩ := ProvableZdr.Gate.Proof.Walk.returning_run run
  exact SinkMiscRows.open_row id raw inner

private theorem connectRow : Row 42 := by
  intro s raw answers cpu r mi valid ran
  exact of_kept fun id => SinkDispatch.dispatch_keep (rfl : catalog.lookup 42 = some _)
    (fun run => SinkMiscRows.connect_row id raw mi.sockets run) ran

private theorem killRow : Row 62 := by
  intro s raw answers cpu r mi valid ran
  exact of_kept fun id => SinkDispatch.dispatch_keep (rfl : catalog.lookup 62 = some _)
    (fun run => SinkMiscRows.kill_row id raw (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) run) ran

set_option maxHeartbeats 2500000 in
/-- Every gate catalog row other than read/readv keeps a surviving pipe nonempty. -/
theorem nonread {s : KernelState} {nr : BitVec 64} {raw answers cpu r} (mi : MachineInv s)
    (valid : PipeBuffersValid s.external) (member : nr.toNat ∈ gateReplyNumbers)
    (other : nr.toNat ≠ 0 ∧ nr.toNat ≠ 19) (ran : Syscalls.execute s.external nr raw answers cpu = .ok r) :
    Survives s.external r.kernel := by
  suffices rows : ∀ n ∈ gateReplyNumbers, n ≠ 0 → n ≠ 19 → Row (BitVec.ofNat 64 n) by
    exact rows nr.toNat member other.1 other.2 mi valid (by simpa using ran)
  intro n mem notRead notReadv
  simp only [gateReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · contradiction
  · exact fun machine buffers done => of_appends (PipeWriteQueue.write_appends machine buffers (by decide) done)
  · exact openRow
  · exact fun _ _ done => of_kept fun j => SinkReply.close_keep j done
  · apply fixed <;> decide
  · exact fun _ _ done => of_kept fun j => SinkReply.mmap_keep j done
  · apply fixed <;> decide
  · apply fixed <;> decide
  · apply fixed <;> decide
  · apply fixed <;> decide
  · contradiction
  · exact fun machine buffers done => of_appends (PipeWriteQueue.write_appends machine buffers (by decide) done)
  · exact dupRow
  · apply fixed <;> decide
  · apply fixed <;> decide
  · exact connectRow
  · apply fixed <;> decide
  · exact execRow
  · apply fixed <;> decide
  · exact killRow
  · apply fixed <;> decide
  · apply fixed <;> decide
  · apply fixed <;> decide
  · apply fixed <;> decide
  · apply fixed <;> decide
  · apply fixed <;> decide
  · exact exitRow
  · exact fun _ _ done => of_kept fun j => SinkReply.pipe2_keep j done
  · apply fixed <;> decide
  · apply fixed <;> decide

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeReadDrain
