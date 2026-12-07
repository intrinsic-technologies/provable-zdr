import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputPayload
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRecordChild

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs
open Sub.Kept Census WriteCensus Pid1Entries.Phase

/-- The marker arm has drained the pipe and sealed the unstarted frame. -/
def MarkerExit : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x405cec →
    ∃ (keys : Keys) (j r : Nat) (f : Frame) (st : BitVec 32), W keys j r f (monAt installed h) ∧ sealRep keys j unstarted = some f ∧
      Word s 0x447ba8 (1 : BitVec 64) ∧ Word s 0x447ac4 st ∧ Word s 0x447fb0 (0x44e040 : BitVec 64)

/-- The output arm has drained the pipe and still holds the count before its byte swap. -/
def OutputExitBytes : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x405cee →
    ∃ (keys : Keys) (j r : Nat) (f : Frame) (st : BitVec 32) (out : ByteArray) (ov : BitVec 64),
      W keys j r f (monAt installed h) ∧ sealRep keys j (frameOf (observedEnding ⟨st⟩ none) out) = some f ∧
      Word s 0x447ba8 (0 : BitVec 64) ∧ Word s 0x447ac4 st ∧ Word s 0x447fb0 (0x44e040 : BitVec 64) ∧
      Word s 0x447a98 ov ∧ (ov = 0 ↔ out.size ≤ 0x3618) ∧
      (s.regValue .rsi).setWidth 32 = BitVec.ofNat 32 (recordUsed out) ∧ OutputPayload s out []

private def joinRow : Row where
  anchors := [.at 0x405cec,.at 0x405cee]
  live := [.at 0x405cf0]
  regs := [.rsi]
  bytes := [(0x447a98,0x447fb8),(0x5510f1,0x554712)]

/-- The two drain-loop exits suffice for the entire join. The final instruction
of the output arm byte-swaps the actual used count. Intervening edges preserve
the sealed frame, the local words and all record bytes. -/
theorem childJoin_of_exits (source : ReachedSource) (zero : Zeroed) (prep : RowHolds Prep)
    (marker : MarkerExit) (output : OutputExitBytes) : ChildJoin := by
  intro h s w inv sel ip
  have row := Row.holds_src joinRow (by decide +kernel) (by simp [joinRow]) (by
    intro p hp
    cases (List.mem_singleton.mp hp : p = Span.at 0x405cf0)
    exact calls_quiet (by decide +kernel) (by decide +kernel)) (by simp [joinRow]) inv (source inv)
  obtain ⟨h0,⟨t,d,u,es⟩,v,rest,i,split,ia,dec,active,anch,regs,bytes,stay,_⟩ :=
    row _ (here_capture sel) ⟨_,List.mem_singleton_self _,by
      exact ⟨Nat.le_of_eq (congrArg BitVec.toNat ip).symm,Nat.le_of_eq (congrArg BitVec.toNat ip),List.nil_prefix⟩⟩
  cases (show d = .run i from dec)
  let e : Edge := ⟨t,.run i,u,es⟩
  have run := reached_edge inv.reached e (by rw [split]; simp [e])
  have waiting {keys j r f} (wm : W keys j r f (monAt installed h0)) : W keys j r f (monAt installed h) := by
    rw [split]
    apply waiting_along (e :: rest) h0 wm
    intro x mem c call parent
    rcases List.mem_cons.mp mem with rfl | later
    · simp [e,Edge.call] at call
    · obtain ⟨pre,post,cut⟩ := List.append_of_mem later
      have whole : h = (h0 ++ e :: pre) ++ x :: post := by rw [split,cut]; simp [e]
      obtain ⟨⟨_,prior⟩,_⟩ := inv_around inv whole
      obtain ⟨ctx,here,site⟩ := call_site (fun ii => (source ii).machine) prior call parent
      obtain ⟨p,listed,lo,hi,_⟩ := stay pre x post cut ctx here (row_reached site)
      exact quietSpans_sound (l := joinRow.live ++ joinRow.anchors) (by decide +kernel) listed lo hi site
  have localWord {a n} {val : BitVec n} (prior : Word t a val) (lo : 0x447a98 ≤ a)
      (hi : a+n/8 ≤ 0x447fb8) (keep : ∀ a, Control.gateByte u a = Control.gateByte t a) : Word s a val :=
    prior.of_bytes fun k hk => (bytes _ ⟨(0x447a98,0x447fb8),by simp [joinRow],by change 0x447a98 ≤ a+k; omega,
      by change a+k < 0x447fb8; omega⟩).trans (keep _)
  have recordByte {k} (hk : k < 0x3621) (keep : ∀ a, Control.gateByte u a = Control.gateByte t a) :
      Control.gateByte s (0x5510f1+k) = Control.gateByte t (0x5510f1+k) :=
    (bytes _ ⟨(0x5510f1,0x554712),by simp [joinRow],by change 0x5510f1 ≤ 0x5510f1+k; omega,
      by change 0x5510f1+k < 0x554712; omega⟩).trans (keep _)
  obtain ⟨p,hp,lo,hi,_⟩ := anchored_plain (rfl : joinRow.returns = []) anch
  simp only [joinRow,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · have pc : t.RIP = 0x405cec := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
    obtain ⟨keys,j,r,f,st,wm,sealed,count,status,base⟩ := marker ia active pc
    have record := rec_on source zero prep (recA_holds source) ia active ⟨⟨0x405cea,0x405cec,[]⟩,by simp [RecA],
      by change 0x405cea ≤ t.RIP.toNat; rw [pc]; decide,by change t.RIP.toNat ≤ 0x405cec; rw [pc]; decide,List.nil_prefix⟩
    have keep (a : Nat) := (W4011a0P19.write405cec ia active pc run).1 a (fun h => h)
    exact ⟨keys,j,r,f,unstarted,1,0,st,0,waiting wm,sealed,localWord count (by decide) (by decide) keep,
      localWord status (by decide) (by decide) keep,localWord base (by decide) (by decide) keep,
      fun _ k hk => (recordByte hk keep).trans (record k hk),fun no => (no rfl).elim⟩
  · have pc : t.RIP = 0x405cee := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
    obtain ⟨keys,j,r,f,st,out,ov,wm,sealed,count,status,base,over,flag,len,payload⟩ := output ia active pc
    obtain ⟨eff,_,_,keep⟩ := reg_step F4011a0P19.row405cee (d := .rsi) (fun _ => rfl)
      W4011a0P19.write405cee ia active pc run
    have writes : u.regValue .rsi = (bswapSpec ((t.regValue .rsi).setWidth 32)).setWidth 64 := eff.writes
    have swapped : (s.regValue .rsi).setWidth 32 = bswapSpec (BitVec.ofNat 32 (recordUsed out)) := by
      have same : s.regValue .rsi = u.regValue .rsi := regs .rsi (by simp [joinRow])
      rw [same,writes,len]; simp
    exact ⟨keys,j,r,f,_,0,ov,st,_,waiting wm,sealed,localWord count (by decide) (by decide) keep,
      localWord status (by decide) (by decide) keep,localWord base (by decide) (by decide) keep,
      fun one => absurd one (by decide),fun _ => ⟨localWord over (by decide) (by decide) keep,swapped,
        shape_output st out ov flag,fun k hk region => (recordByte hk keep).trans (payload.eof st k hk region)⟩⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
