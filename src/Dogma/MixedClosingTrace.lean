import Dogma.MixedClosingLedger




set_option autoImplicit false
namespace Dogma.Windup.MixedClosing
open Disposal

theorem paid_iff {f n r} (h : close f = some (n,r)) (i : Key) :
    i ∈ sent (payments f) ↔ ∃ q ∈ f.claims, q.obligation.object = .thing i := by
  constructor
  · intro m
    have v := ((close_iff ..).mp h).1
    obtain ⟨d,u,o⟩ := (sent_iff ..).mp m
    obtain ⟨q,b,t⟩ := Joint.collect.mp u
    rcases Joint.append.mp b with a|a
    · have g := (v.each a).1.2.2 d t
      exact ⟨q,a,g.1.2.2.1.2.2.2.1.trans o⟩
    · have l := v.2.2.2.2.2.2.2.2.1 q (Joint.append.mpr (.inr a))
      have e := (l.2.1.2.2 d t).1.2.2.1.2.2.2.1.trans o
      rw [l.2.2.2.2.1] at e
      cases e
  · rintro ⟨q,m,o⟩
    exact (settledThing h m o).2.2.2.2

variable {p : Inventory} {xs ys : List Act} {n : Nat} {ks : List Key}

theorem stockByDebt (ok : distribute p xs = some (n,ks)) (i : Key) :
    i ∈ ks ↔ i ∈ ids p ∧ (¬ ∃ q ∈ p.file.claims, q.obligation.object = .thing i) ∧
      (¬ ∃ who, Delivered (residue p) xs i who) := by
  rw [Disposal.stock_iff ((bridge ..).mp ok).2 i,residue_iff,paid_iff (balance ok).1,and_assoc]

private theorem fundsOnlyMoney {f : File} (v : Checked f) :
    sent (f.funds.bind Series.acts) = [] := by
  cases eq : sent (f.funds.bind Series.acts) with
  | nil => rfl
  | cons i ks =>
    have mem : i ∈ sent (f.funds.bind Series.acts) := by rw [eq]; exact List.mem_cons_self ..
    obtain ⟨d,u,o⟩ := (sent_iff ..).mp mem
    obtain ⟨r,m,t⟩ := Joint.collect.mp u
    obtain ⟨_,_,z,run,_⟩ := v.2.2.2.2.2.2.2.2.2.2.1 r m
    obtain ⟨start,adm,_⟩ := (Fund.computed ..).mp run
    rcases (adm.2 d t).2 with ⟨a,_⟩|⟨a,_⟩
    · have g := a.2.2.1.2.2.2.1.trans o
      cases g
    · have g : r.plan.opening.obligation.object = .thing i := a.2.2.1.2.2.2.1.trans o
      simp only [Fund.ready,Bool.and_eq_true,beq_iff_eq,and_assoc] at start
      rw [start.2.1] at g
      cases g

private theorem join {α : Type} {a b : List α} (s : Many.Distinct a) (t : Many.Distinct b)
    (apart : ∀ i ∈ a, i ∉ b) : Many.Distinct (a ++ b) := by
  induction s with
  | nil => exact t
  | cons no _ ih =>
    rw [List.cons_append]
    exact .cons (fun m => (Joint.append.mp m).elim no (apart _ (List.mem_cons_self ..)))
      (ih fun i u => apart i (List.mem_cons_of_mem _ u))

theorem singleUse (ok : distribute p xs = some (n,ks)) :
    Many.Distinct (sent (journal p.file ++ xs)) := by
  have h := ((distribute_iff ..).mp ok).1
  rw [sent_append,journal,sent_append,fundsOnlyMoney h.checked,List.append_nil]
  exact join h.1.1.2.2.2.1 h.2.2.2.2.2.1 (fun _ u => (unavailable ok u).2.2.1)

private theorem cut {d : Act} (m : d ∈ xs) : ∃ a b, xs = a ++ d :: b := by
  induction xs with
  | nil => cases m
  | cons e es ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨[],es,rfl⟩
    · obtain ⟨a,b,rfl⟩ := ih m
      exact ⟨e :: a,b,rfl⟩



theorem wholeReceipt (ok : distribute p xs = some (n,ks)) {q : Book} {i : Key}
    (m : q ∈ p.file.claims) (o : q.obligation.object = .thing i) :
    Received q.obligation p.file.entry.when (journal p.file ++ xs) 1 := by
  have v := ((distribute_iff ..).mp ok).1.checked
  obtain ⟨_,_,_,_,d,e,u,g,t⟩ := v.item m ((isThing_iff ..).mpr ⟨i,o⟩)
  have row : d ∈ q.settled := by rw [e]; exact List.mem_cons_self ..
  have full : d ∈ journal p.file ++ xs :=
    Joint.append.mpr (.inl (Joint.append.mpr (.inl (Joint.collect.mpr
      ⟨q,Joint.append.mpr (.inl m),row⟩))))
  obtain ⟨a,b,w⟩ := cut full
  have dist := singleUse ok
  have obj := g.2.2.1.2.2.2.1.symm.trans o
  have mem : i ∈ sent [d] := (sent_iff ..).mpr ⟨d,List.mem_cons_self ..,obj⟩
  rw [w,sent_append] at dist
  have before : i ∉ sent a := fun k =>
    disjoint dist k ((sent_iff ..).mpr ⟨d,List.mem_cons_self ..,obj⟩)
  have after : i ∉ sent b := by
    change Many.Distinct (sent a ++ sent ([d] ++ b)) at dist
    rw [sent_append,←List.append_assoc] at dist
    exact disjoint dist (Joint.append.mpr (.inr mem))
  have tail := otherItems q.obligation i o p.file.entry.when b [] after
  rw [List.append_nil] at tail
  have time : d.time.through p.file.entry.when = true := by simp [Moment.through,t]
  rw [←received_iff,w,otherItems _ i o _ _ _ before,volume,
    if_pos ⟨time,(direct_iff ..).mpr g⟩,tail,u,volume]

theorem prefixBalance (ok : distribute p (xs ++ ys) = some (n,ks)) :
    distribute p xs = some (spent ys + n,remaining p (payments p.file ++ xs)) ∧
    ∀ i, i ∈ ks ↔ i ∈ remaining p (payments p.file ++ xs) ∧ i ∉ sent ys := by
  obtain ⟨⟨a,b,c,d,e,f,g,j⟩,pay⟩ := (bridge ..).mp ok
  rw [←List.append_assoc,List.map_append] at e f
  obtain ⟨pre,rest⟩ := Disposal.prefixBalance pay
  rw [remaining_eq] at pre rest
  exact ⟨(bridge ..).mpr ⟨⟨a,b,c,d,distinctPrefix e,distinctPrefix f,g,
    fun x m => j x (Joint.append.mpr (.inl m))⟩,pre⟩,rest⟩

end Dogma.Windup.MixedClosing
