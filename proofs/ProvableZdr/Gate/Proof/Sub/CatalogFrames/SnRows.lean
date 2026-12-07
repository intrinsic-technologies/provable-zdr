import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SealedNoKvm
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PipesRowsA

/-! # Rows that keep the files: lseek, close, dup2, pipe2, socket

A row with footprint `{ files := false }` (3 `close`, 33 `dup2`, 293 `pipe2`) needs the tty frame,
and, under the premises of `HandlerEffect.tables`, the files (`SN`'s `SealedFrame`) and no KVM object
(`SN`'s second half) (`handlerFrame_of_sn`); with `pipes := false` too (8 `lseek`, 41 `socket`),
the pipe table (`handlerFrame_of_snPipes`, from `PipesRowsA`). Each part is a walk. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

/-- A row that keeps the files: its tty frame and its `SN` frame. -/
theorem handlerFrame_of_sn {nr : Nat} {handler : Handler} (row : footprint nr = { files := false })
    (tty : ∀ raw, Walk.Act TtyKept (handler raw)) (sn : ∀ raw, Walk.Act SN (handler raw)) :
    HandlerFrame nr handler := by
  intro raw _ _ _ ran
  refine ⟨fun _ => tty raw ran, fun sealed free _ => ?_⟩
  have kept := sn raw ran
  rw [row]
  exact ⟨fun _ => kept.1 sealed, fun p => absurd p (by decide), fun o => absurd o (by decide),
    fun _ => kept.2 free⟩

/-- A row that keeps the files and the pipes. -/
theorem handlerFrame_of_snPipes {nr : Nat} {handler : Handler}
    (row : footprint nr = { files := false, pipes := false })
    (tty : ∀ raw, Walk.Act TtyKept (handler raw)) (sn : ∀ raw, Walk.Act SN (handler raw))
    (pipes : ∀ raw, Walk.Act PipesEq (handler raw)) : HandlerFrame nr handler := by
  intro raw _ _ _ ran
  refine ⟨fun _ => tty raw ran, fun sealed free _ => ?_⟩
  have kept := sn raw ran
  rw [row]
  exact ⟨fun _ => kept.1 sealed, fun _ => pipes raw ran, fun o => absurd o (by decide),
    fun _ => kept.2 free⟩

/-! ## Releases after a table update

`KernelData.releaseOpenFile` is pure (lean-x86): `close` and `dup2` release the old
description of an updated table, so the leaf is `releaseOpenFile` of an update `m` of the source.
Unfolding the release there times out; the leaves below step over it to the update. -/

theorem sn_releaseOpenFile_after {k m : KernelData} {x : OpenFileId} (h : SN k m) :
    SN k (m.releaseOpenFile x) := h.trans (SN.releaseOpenFilePure m x)

theorem tk_releaseOpenFile_after {k m : KernelData} {x : OpenFileId} (h : TtyKept k m) :
    TtyKept k (m.releaseOpenFile x) := h.trans (TtyKept.same (OpenRelease.releaseOpenFilePure m x).ttys)

local macro_rules | `(tactic| sn_base) => `(tactic| (with_reducible refine sn_releaseOpenFile_after ?_))
local macro_rules | `(tactic| tty_base) => `(tactic| (with_reducible refine tk_releaseOpenFile_after ?_))

/-! ## Walks -/

set_option maxHeartbeats 8000000 in
theorem sn_lseek a : Walk.Act SN (Files.Lseek.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem sn_close a : Walk.Act SN (Files.Close.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem sn_dup2 a : Walk.Act SN (Files.Dup2.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem sn_pipe2 a b : Walk.Act SN (Pipe.create a b) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
/-- lean-x86: the socket create is `Socket.Create.execute`. -/
theorem sn_socket a : Walk.Act SN (Socket.Create.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem tk_lseek a : Walk.Act TtyKept (Files.Lseek.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem tk_close a : Walk.Act TtyKept (Files.Close.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem tk_dup2 a : Walk.Act TtyKept (Files.Dup2.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem tk_pipe2 a b : Walk.Act TtyKept (Pipe.create a b) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem tk_socket a : Walk.Act TtyKept (Socket.Create.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

/-! ## The rows -/

theorem frame_3 : HandlerFrame 3 (Handler.returning fun raw => Files.Close.execute (Files.Close.Arguments.decode raw)) :=
  handlerFrame_of_sn rfl (fun _ => act_returning (tk_close _)) (fun _ => act_returning (sn_close _))

theorem frame_33 : HandlerFrame 33 (Handler.returning fun raw => Files.Dup2.execute (Files.Dup2.Arguments.decode raw)) :=
  handlerFrame_of_sn rfl (fun _ => act_returning (tk_dup2 _)) (fun _ => act_returning (sn_dup2 _))

theorem frame_293 : HandlerFrame 293 (Handler.returning fun raw => growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) :=
  handlerFrame_of_sn rfl (fun _ => act_returning (tty_growing (tk_pipe2 _ _)))
    (fun _ => act_returning (sn_growing (sn_pipe2 _ _)))

theorem frame_8 : HandlerFrame 8 (Handler.returning fun raw => Files.Lseek.execute (Files.Lseek.Arguments.decode raw)) :=
  handlerFrame_of_snPipes rfl (fun _ => act_returning (tk_lseek _)) (fun _ => act_returning (sn_lseek _))
    (fun _ => act_returning (pe_lseek _))

theorem frame_41 : HandlerFrame 41 (Handler.returning fun raw => Socket.Create.execute (Socket.Create.Arguments.decode raw)) :=
  handlerFrame_of_snPipes rfl (fun _ => act_returning (tk_socket _)) (fun _ => act_returning (sn_socket _))
    (fun _ => act_returning (pe_socket _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
