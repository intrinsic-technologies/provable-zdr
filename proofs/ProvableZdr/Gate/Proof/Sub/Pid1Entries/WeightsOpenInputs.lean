import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsCryptoFacts
import ProvableZdr.Gate.Proof.Files.CreateInterleave

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

set_option maxRecDepth 100000

/-- The marker's authenticated input or its pending failure, at a setup instruction. -/
private def OpenMaterial (h : List Edge) (s : KernelState) : Prop :=
  (monAt installed h).session.phase = .sending fail .paused ∨
  ∃ kw j chunk plain, kw.size = 16 ∧ j < chunkCount ∧ chunk.size = chunkSize j + 16 ∧
    bytesAt s 0x4510a0 kw ∧ bytesAt s 0x5510d8 (littleBytes 4 j) ∧ bytesAt s 0x4510c0 chunk ∧
    openChunk kw j chunk = some plain

private theorem setupMaterial {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401395) (ch : chain <+: callSites h) : OpenMaterial h s := by
  have on : ∃ p ∈ openInputs.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x40133a,0x401395,chain⟩, by simp [openInputs], by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, ch⟩
  obtain ⟨h0, e, _, rest, i, split, src, dec, active, anch, _, bytes, stay, _⟩ :=
    Row.holds openInputs openInputs_closed (by simp [openInputs]) (fun p mem =>
      Phase.calls_quiet (List.all_eq_true.mp (by decide +kernel : openInputs.live.all Phase.noSys = true) _ mem)
        (List.all_eq_true.mp (by decide +kernel : openInputs.live.all Phase.noCrypto = true) _ mem))
      (by simp [openInputs]) inv _ (here_capture sel) on
  rcases anch with ⟨_, p, mem, pos⟩ | ⟨_, bad, _⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x400da8 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
    obtain ⟨kw, _, j, chunk, kwSz, _, kwAt, dataAt, jAt, jLt, len, phase⟩ := weightsMarkerData src active ip
    cases result : openChunk kw j chunk with
    | none =>
      left
      rw [result] at phase
      rw [split]
      exact Sub.SealSite.quiet_stretch _ phase (since_quiet (r := openInputs) (by decide +kernel)
        (split ▸ inv) dec stay)
    | some pt =>
      have keep {a} (lo : 0x4510a0 ≤ a) (hi : a < 0x5510dc) :
          Control.gateByte s a = Control.gateByte e.before a :=
        (bytes a ⟨_, List.mem_singleton_self _, lo, hi⟩).trans
          ((WriteCensus.W400980P1.write400da8 src active ip (Phase.anchor_step inv split dec)).1 a (fun no => no))
      have jSz := Receive.littleBytes4_size j
      have limit : chunkSize j = 672000 ∨ chunkSize j = 1048576 := by unfold chunkSize; split <;> simp
      exact .inr ⟨kw,j,chunk,pt,kwSz,jLt,len,
        Receive.bytesAt_of_gateByte_eq kwAt (by omega) (fun i hi => keep (by omega) (by omega)),
        Receive.bytesAt_of_gateByte_eq jAt (by omega) (fun i hi => keep (by omega) (by omega)),
        Receive.bytesAt_of_gateByte_eq dataAt (by omega) (fun i hi => keep (by omega) (by omega)), result⟩
  · simp [openInputs] at bad

theorem soloQuiet {e : Edge} (mi : MachineInv e.before) (solo : CryptoBridge.Solo pid1 e.before) :
    Sub.SealSite.QuietEdge e := by
  intro c call pid
  obtain ⟨task, entry, _, found, carries, _⟩ := Sub.SealSite.call_site mi call pid
  obtain ⟨t, ft, user⟩ := solo.user
  cases Option.some.inj (found.symm.trans ft)
  rw [user] at carries
  rcases carries with nope | ⟨_,nope⟩ | ⟨_,nope⟩ <;> contradiction

private theorem callMaterial (entry : Receive.WeightsEntry) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401398) (ch : chain <+: callSites h) : OpenMaterial h s := by
  obtain ⟨pre,e,rest,i,_,split,src,dec,active,ip,step,idle,_⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyCmp ProvableZdr.Gate.Proof.Pid1Entries.State.cmp_history)
      (Invariant.prefixMachineInv inv) (Pid1Phase.prior_transfers inv) inv sel 0x401395 0x401398 pc
      (by unfold ProtectedInterior; decide +kernel) (by decide) (by decide)
  have stack : callStack h = callStack pre := by
    rw [split, ← List.singleton_append, ← List.append_assoc,
      (privconst% ProvableZdr.Gate.Census.LiveCryptoDF ProvableZdr.Gate.Proof.Census.LiveCryptoDF.callStack_append_keep)
        _ rest (fun y hy => Coverage.stackChange_of_peer (idle y hy)), callStack_snoc]
    rw [CallSetup.stackChange_of_keepPC (e := e) (by rw [ip]; decide +kernel)]
    rfl
  have ch0 : chain <+: callSites pre := by simpa only [callSites, stack] using ch
  have probe := cryptoPoints entry src active (weighedSite src active (by decide : 0x400dbe ∈ chain) ch0 (by rw [ip]; decide))
  have solo := probe.setup ip
  obtain ⟨_, ext⟩ := plain F4011a0P00.row401395 src.endpoint.refined.machine active ip step (fun _ => rfl)
  have soloU : CryptoBridge.Solo pid1 e.after := solo.of_tables (by unfold CryptoBridge.KernelTables; rw [ext])
  have path := (last_segment (split ▸ inv.reached)).2
  have view := (privconst% ProvableZdr.Gate.Proof.Files.CreateInterleave ProvableZdr.Gate.Proof.Files.idle_slice) path soloU idle
  rcases setupMaterial src active ip ch0 with failed | ⟨kw,j,chunk,pt,ks,js,size,kwAt,jAt,dataAt,opened⟩
  · left
    rw [split]
    apply Sub.SealSite.quiet_stretch _ failed
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact soloQuiet (parts_of_inv src).machine solo
    · obtain ⟨l,r,eq⟩ := List.append_of_mem mem
      rw [eq] at path
      have path0 := ((privconst% ProvableZdr.Gate.Proof.Files.CreateInterleave ProvableZdr.Gate.Proof.Files.before_edge) path).1
      have initial := (privconst% ProvableZdr.Gate.Proof.Files.CreateInterleave ProvableZdr.Gate.Proof.Files.idle_slice) path0 soloU
        (fun z hz => idle z (eq ▸ List.mem_append_left _ hz))
      exact soloQuiet (Invariant.prefixMachineInv inv y (split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem))) (initial.solo soloU)
  · have transfer {a bs} (x : bytesAt e.before a bs) : bytesAt s a bs := by
      simpa only [bytesAt, memory, KernelData.task?, KernelData.space?, view.tasks, view.spaces, view.backing, ext] using x
    exact .inr ⟨kw,j,chunk,pt,ks,js,size,transfer kwAt,transfer jAt,transfer dataAt,opened⟩

/-- The actual AES operands at the call agree with the parser's WEIGHTS marker. -/
theorem openAtCall (entry : Receive.WeightsEntry) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401398) (ch : chain <+: callSites h) :
    (monAt installed h).session.phase = .sending fail .paused ∨
    ∃ kw j chunk plain, j < chunkCount ∧ bytesAt s 0x5510d8 (littleBytes 4 j) ∧
      Receive.WeightsCaller s kw j chunk ∧ openChunk kw j chunk = some plain := by
  rcases callMaterial entry inv sel pc ch with bad | ⟨kw,j,chunk,pt,ks,js,size,kwAt,jAt,dataAt,result⟩
  · exact .inl bad
  obtain ⟨kw',j',chunk',js',idx,args⟩ := (cryptoPoints entry inv sel (weighedSite inv sel
    (by decide : 0x400dbe ∈ chain) ch (by rw [pc]; decide))).caller pc
  obtain rfl : j = j' := littleBytes4_inj (by unfold chunkCount at js; omega)
    (by unfold chunkCount at js'; omega) (bytesAt_unique (by rw [Receive.littleBytes4_size, Receive.littleBytes4_size]) jAt idx)
  obtain rfl : kw = kw' := bytesAt_unique (ks.trans args.keySize.symm) kwAt args.keyBytes
  obtain rfl : chunk = chunk' := bytesAt_unique (size.trans args.size.symm) dataAt args.dataBytes
  exact .inr ⟨_,_,_,_,js',idx,args,result⟩

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
