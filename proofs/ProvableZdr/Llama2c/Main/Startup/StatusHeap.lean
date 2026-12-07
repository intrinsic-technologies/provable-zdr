import ProvableZdr.Llama2c.Main.Startup.StatusResources
import ProvableZdr.Llama2c.Main.Startup.StatusCaller
import ProvableZdr.Llama2c.Main.Startup.ReachedHeapRoom

namespace ProvableZdr.Llama2c.Main.Startup.Status
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Musl Mallocng

theorem Path.resources {base tid x t y u rs} (walk : Path tid x t y u rs)
    (res : Resources base x.machine.external) (scope : Scope.inside t) (valid : ∀ r ∈ rs, tlsReply r) :
    Resources base y.machine.external := by
  induction walk with
  | refl => exact res
  | next ag hr hs actual ru rest ih =>
    have old := runningRel ag hr
    have new_ := runningRel (ag.run Img.instrs.runRule actual) ru
    have stored := step_store (Resources.ops base) hs (old.store ▸ res)
    exact ih (new_.store ▸ stored) (Scope.next old.boundary scope hs) valid
  | call ag hr hs site actual phase pending reply running rest ih =>
    have old := (runningRel ag hr).boundary
    have ay := ag.run Img.instrs.runRule actual
    have current := res.phase phase hr.current
    obtain ⟨_,_,addr⟩ := site.cont
    have block := Scope.pendingBlock old scope hs site.func
    have ok := valid _ (.head _)
    obtain ⟨_,fn,stack,_,_⟩ := returned ay pending current.heap.ready site.func block ⟨_,addr⟩ ok (current.tidBound _ pending.current) reply running
    exact ih (resourcesReply ay pending current site.func block ⟨_,addr⟩ ok reply)
      ⟨fn ▸ (Scope.pending old scope hs).1,stack ▸ (Scope.pending old scope hs).2⟩ (fun r h => valid r (.tail _ h))

theorem Resources.finish {base u o} (h : Resources base u.cursor.store) (ret : ReturnThread Img.image [] o u) :
    Resources base o.store := by
  obtain ⟨_,_,_,_,out⟩ := ret
  have done_ := Block.eval_store (Resources.ops base) u.cursor.body u.cursor.scope _ h
  change TransferStore (Resources base) (u.cursor.finish (dialect Img.image.code)) at done_
  rwa [out] at done_

theorem Resources.kept {base a b W} (h : Resources base a) (writes : KeptBytes a b W) : Resources base b := by
  obtain ⟨back,eq⟩ := writes.eq
  have off : Linux.OffSpace a b := ⟨writes.nextPage,fun pg j hj away => writes.cells pg j hj (fun _ _ _ _ => away _)⟩
  rw [eq] at off ⊢
  exact h.backing back off

theorem Resources.timers {base a b} (h : Resources base a) (time : TimersExpired a b) : Resources base b := by
  cases time with
  | refl => exact h
  | expire _ found target armed _ => exact (h.unarmed _ _ _ _ found target armed).elim

theorem Resources.main {base s o d} (h : Resources base o.store) (main : MainInput s o d) : Resources base d.mem := by
  obtain ⟨n,xs,before,after⟩ := main.memory
  exact (((h.timers before).kept (Constructor.Window.writes xs)).timers after)

/-- The particular main reached after the TLS return has the allocator kernel
    state and its complete 32 KiB geometric precondition in a single store. -/
theorem Resources.heapHere {s c o rs d tid input launch}
    (load : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid)
    (h : Input s c) (init : Initialized s c o rs) (main : MainInput s o d)
    (res : Resources s.external o.store) (foreign : List Range) (mapped : RangesMapped s.external foreign) :
    Llama2c.Calls.HeapHere ⟨Img.code,foreign⟩ (emptyHeap (spaceDataPages (Memory.space s.external))) 0x418078 []
      d.mem (Boot.initialRsp s) 32768 0 :=
  main.heapHere load h init (res.main main).heap foreign mapped

end ProvableZdr.Llama2c.Main.Startup.Status
