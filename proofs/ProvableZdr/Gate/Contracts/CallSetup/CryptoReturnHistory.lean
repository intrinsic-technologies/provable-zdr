import ProvableZdr.Gate.Proof.Crypto.History

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs.Bridge

private theorem beforeEach {P : KernelState → Prop} {s xs t}
    (path : CryptoBridge.Edges pid1 (fun _ _ _ => True) s xs t)
    (start : P s) (after : ∀ e ∈ xs, P e.after) : ∀ e ∈ xs, P e.before := by
  induction path with
  | nil => simp
  | cons _ _ _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact start
    · exact ih (after _ List.mem_cons_self) (fun x hx => after x (List.mem_cons_of_mem _ hx)) e later

/-- A measured wrapper crossing back into gate text has just reached the first return
of the archived CALL. The same interval supplies both the result and the SysV frame. -/
theorem cryptoFirstReturnHistory {h s i u es v}
    (liveCrypto : Control.LiveCrypto h s) (selected : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v)
    (lo : 0x400000 ≤ u.RIP.toNat) (hi : u.RIP.toNat < 0x407000) :
    ∃ pre e tail im ret old, h = pre ++ e :: tail ∧ Invariant installed pre e.before old ∧
      CryptoCall im e ret ∧ u.RIP.toNat = ret ∧ CallReturned e.after.RIP.toNat e.after u ∧
      SysVPreserved e.before u ∧
      (∀ z ∈ tail ++ [⟨s,.run i,u,es⟩], ¬ (ParentUser z.before ∧ z.before.RIP.toNat = ret ∧
        reg z.before .rsp = reg e.before .rsp)) ∧
      (ParentUser u ∧ u.RIP.toNat = ret ∧ reg u .rsp = reg e.before .rsp) := by
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
  obtain ⟨pre,e,tail,im,ret,split,call,c,trace,inside,r,n,path,active⟩ := liveCrypto
  have form := c.cert.covered active selected
  have done : CryptoBridge.Done pid1 c.boundary c.watch c.final u := by
    cases path with
    | next first rest =>
      obtain ⟨z,ordinary,next⟩ := c.cert.advance active selected form first i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
      have current := ((c.ownFrame active ordinary).tables.project KernelData.current (fun _ _ => rfl)).trans selected
      have here := (c.active next current).1.rip
      obtain ⟨bytes,site,_⟩ := c.formBytes (c.cert.covered next current)
      have range : im.text.base + im.text.lengths.size ≤ 0x400000 ∨ 0x408000 ≤ im.text.base := by
        cases im <;> decide +kernel
      obtain ⟨off,bound,location,_,_⟩ := site
      rw [here] at location
      change u.RIP.toNat = im.text.base + off at location
      omega
    | last lastStep =>
      obtain ⟨z,ordinary,done⟩ := c.cert.finish active selected form lastStep i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
      exact done
  obtain ⟨ref,_⟩ := done.user
  have user : ParentUser u := ⟨ref.selected,by rw [← Option.some_get ref.present]; exact ref.user⟩
  have pc := (congrArg BitVec.toNat done.pc).trans c.returnPC
  let avoids (k : KernelState) := k.external.current = some pid1 →
    ¬ (k.RIP = c.boundary.rip ∧ k.regValue .rsp = c.boundary.rsp)
  have states := beforeEach (P := avoids) trace (c.inside c.entry) inside
  have off {k} (skip : avoids k) :
      ¬ (ParentUser k ∧ k.RIP.toNat = ret ∧ reg k .rsp = reg e.before .rsp) := by
    rintro ⟨who,ip,sp⟩
    exact skip who.1 ⟨BitVec.toNat_inj.mp (ip.trans c.returnPC.symm),
      (BitVec.toNat_inj.mp sp).trans c.returnSP.symm⟩
  have full : Invariant installed (pre ++ e :: (tail ++ [⟨s,.run i,u,es⟩])) u v := by
    simpa only [split,List.append_assoc,List.cons_append] using after
  have noReturn : ∀ z ∈ tail ++ [⟨s,.run i,u,es⟩], ¬ (ParentUser z.before ∧ z.before.RIP.toNat = ret ∧
      reg z.before .rsp = reg e.before .rsp) := by
    intro z hz
    rcases List.mem_append.mp hz with earlier | last
    · exact off (states z earlier)
    · obtain rfl := List.mem_singleton.mp last
      exact off (c.inside active)
  have returned := And.intro user (And.intro pc (congrArg BitVec.toNat (done.sp.trans c.returnSP)))
  obtain ⟨old,prior,interval⟩ := crypto_interval_of_history full call (entry := e.after.RIP.toNat) rfl
    noReturn returned
  exact ⟨pre,e,tail,im,ret,old,split,prior,call,pc,interval,(c.returnRegisters prior.endpoint call interval).1,
    noReturn,returned⟩

theorem cryptoReturnHistory {h s i u es v}
    (liveCrypto : Control.LiveCrypto h s) (selected : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v)
    (lo : 0x400000 ≤ u.RIP.toNat) (hi : u.RIP.toNat < 0x407000) :
    ∃ pre e tail im ret old, h = pre ++ e :: tail ∧ Invariant installed pre e.before old ∧
      CryptoCall im e ret ∧ u.RIP.toNat = ret ∧ CallReturned e.after.RIP.toNat e.after u ∧
      SysVPreserved e.before u := by
  obtain ⟨pre,e,tail,im,ret,old,split,prior,call,pc,interval,regs,_,_⟩ :=
    cryptoFirstReturnHistory liveCrypto selected step after lo hi
  exact ⟨pre,e,tail,im,ret,old,split,prior,call,pc,interval,regs⟩

end ProvableZdr.Gate.Proof.CallSetup
