import ProvableZdr.Llama2c.Main.Exit.Hooks
import ProvableZdr.Llama2c.Calls.ErrorRoom

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.Musl
open LinuxUserProofs.VM Llama2c.Calls Img Spec Composition Exit.History

/-- The exit cut gives the actual stack window and TLS word in launch memory.
Both the FS word and errno lie strictly below this window. -/
theorem errnoAtCut {l : Launch} {s : KernelState} {c : ExitCall}
    (here : Here Concrete.carry l .exit s) (site : HookAdmission s c) :
    Window c.mem c.rsp 32712 56 ∧ 0x419000 ≤ c.rsp.toNat-32712 ∧
      Mallocng.ErrnoOk (Concrete.heapEnv l) c.mem 0x418078 ∧
      word c.args 53 = 0x418078 ∧ c.args[22].get 1=0 := by
  obtain ⟨ds,H,_,rfl,cut⟩ := here.2.1
  let s := Concrete.atPrefix l ds
  have r : Cleanup.Resources l s (reg s .rsp-968) := cut.extra
  have sp : c.rsp = reg s .rsp := by change word c.args 4 = _; rw [site.args]; unfold activation word; rw [argsOf_get]; rfl
  rw [site.mem,site.args,sp]
  exact ⟨by simpa only [BitVec.sub_add_cancel] using r.window,
    by simpa only [BitVec.sub_add_cancel] using r.stackBase,r.errno,r.fs,r.df⟩

/-- The hook stack stores, exit lock and destructor byte preserve the thread
pointer, so subsequent FILE callbacks can use the ordinary syscall errno frame. -/
theorem tlsWordAfterHooks {l : Launch} {c : ExitCall} {m} (win : Window c.mem c.rsp 32712 56)
    (floor : 0x419000 ≤ c.rsp.toNat-32712)
    (tls : Mallocng.ErrnoOk (Concrete.heapEnv l) c.mem 0x418078) (changed : KeptBytes c.mem m (writes c)) :
    memLoad m 0x418078 64 = 0x418078 ∧ Window m c.rsp 32712 56 ∧ Tls m 0x418078 c.rsp 32712 56 := by
  have below {a : BitVec 64} {n : Nat} (low : a.toNat+n ≤ 0x419000) : Outside c.rsp 32712 56 a n :=
    ⟨Nat.le_trans low (by decide),.inl (Nat.le_trans low floor)⟩
  have outside := below (a:=0x418078) (n:=8) (by decide)
  have apart (w) (hw : w ∈ writes c) : Apart c.mem 0x418078 8 w.1 w.2 := by
    simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact win.outApart outside (x:=(c.rsp-64,64)) ⟨64,by decide,by change 64 ≤ 64+56; decide,rfl⟩
    all_goals apply win.injective.apart <;> first | (unfold NumDisjoint; decide +kernel) | decide +kernel
  have held : memLoad m 0x418078 64 = 0x418078 := (changed.load tls.1.1 apart).trans tls.2.1
  have addr : Musl.errnoSlot m 0x418078 = Mallocng.errnoAddr 0x418078 := by
    unfold Musl.errnoSlot Mallocng.errnoAddr; rw [held]
  refine ⟨held,win.of_space changed.space,changed.readable tls.1,outside,?_,?_⟩
  · rw [addr]; exact changed.writable tls.2.2.2
  · rw [addr]; exact below (by decide)

theorem tlsAfterHooks {l : Launch} {c : ExitCall} {m} (win : Window c.mem c.rsp 32712 56)
    (floor : 0x419000 ≤ c.rsp.toNat-32712)
    (tls : Mallocng.ErrnoOk (Concrete.heapEnv l) c.mem 0x418078) (changed : KeptBytes c.mem m (writes c)) :
    Window m c.rsp 32712 56 ∧ Tls m 0x418078 c.rsp 32712 56 :=
  (tlsWordAfterHooks win floor tls changed).2

end ProvableZdr.Llama2c.Main.Exit
