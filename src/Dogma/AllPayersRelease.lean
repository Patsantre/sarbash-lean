import Dogma.AllPayersTests


set_option autoImplicit false
namespace Dogma.Plural.Passive.Collection

def Released (b : Debt) (t : Moment) (es : List Step) (k p : Person) :=
  ∀ n, ask b t es k [p] n≠some true

theorem paidOff {b t es k p} (ok : Valid b t es)
    (u : k∈b.file.group.holders.ids) (v : p∈b.file.group.payers.ids) :
    Released b t es k p ↔ b.file.face≤received b (Trace.snapshot es b.file.deal t) := by
  have w := exactRemainder ok u p v
  constructor
  · intro h
    have hn := h (b.file.face - received b (Trace.snapshot es b.file.deal t))
    have le := mt w.1.mp hn
    omega
  · intro g n a
    have x := w.2 n a
    have p := ((everybody ok u _ v).mp a).1
    omega

theorem equalEnd {b t es k p q} (ok : Valid b t es)
    (u : k∈b.file.group.holders.ids) (v : p∈b.file.group.payers.ids)
    (w : q∈b.file.group.payers.ids) :
    Released b t es k p ↔ Released b t es k q := by
  rw [paidOff ok u v,paidOff ok u w]

theorem inclusive (b : Debt) (es : List Step) (e : Step) (i : e∈es) :
    paid b e≤received b es := by
  induction es with
  | nil => simp at i
  | cons a es ih =>
    rw [received]
    rcases List.mem_cons.mp i with rfl|m
    · omega
    · have l := ih m;omega

theorem onePayment {b t es p e n} (posted : Posted b e p n)
    (i : e∈Trace.snapshot es b.file.deal t) (h : b.file.face≤n) (k ps u) :
    ask b t es k ps u≠some true := by
  intro g
  have s := inclusive b _ _ i
  simp [paid,(event_iff ..).mpr posted] at s
  obtain ⟨_,_,_,_,_,pos,bound,_⟩ := (filed ..).mp g
  omega

theorem decrease {b : Debt} {xs ys : List Step} {e : Step} {p n}
    (posted : Posted b e p n) (g : ys=xs++[e]) :
    (process b (start b) ys).due=(process b (start b) xs).due-n := by
  rw [g,split_run,process,process]
  have h := (one b (process b (start b) xs) e).1
  simpa [paid,(event_iff ..).mpr posted] using h

namespace Tests
open Trials (moneyIn flat act)

def leftEach (ps : List Step) :=
  (get flat cut ps).map fun z =>
    (z.due,z.excess,ask flat cut ps 20 [10] 1,ask flat cut ps 20 [11] 1)
def loss (n : Nat) := leftEach [moneyIn 1 10 n]

theorem exact :
    loss 99=some (1,0,some true,some true) ∧
    loss 100=some (0,0,some false,some false) ∧
    loss 101=some (0,1,some false,some false) ∧
    leftEach [act 1 (.paid 10 21 (.money 1) 100)]=some (100,0,some true,some true) ∧
    leftEach [{moneyIn 1 10 100 with deal:=18}]=some (100,0,some true,some true) ∧
    ask (vehicle 1) cut [goods 1] 20 [10,11] 1=some false ∧
    ask (vehicle 1) cut [goods 1] 20 [11] 1=some false := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Plural.Passive.Collection
