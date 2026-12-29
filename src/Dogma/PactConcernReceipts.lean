import Dogma.PactConcernPosition

set_option autoImplicit false
namespace Dogma.Cession.Votes.PactConcern
open PactQuorum Plural.Active







def answer (n : Nat) : Balance.Answer :=
  if n = 0 then .closed else .ready n false .choice



def Direct (d : Dossier) (ws : List Wire) :=
  Trace.Admissible ws ∧ ∀ w ∈ ws, w.what.recipient = d.x.move.next ∧
    w.what.giver = d.x.right.b.debtor ∧ w.what.object = d.x.right.b.object ∧ 0 < w.what.units

def routeToNew (d : Dossier) := {d.x.right.b with creditor := d.x.move.next}

private theorem walk_due (f : FileAt) (ws : List Wire) (z : Plural.Passive.Book) :
    ∃ o, walk .fixed .all f [] z ws = some o ∧ o.due = z.due - total ws := by
  induction ws generalizing z with
  | nil => exact ⟨z,rfl,rfl⟩
  | cons w ws ih =>
    have perm : Plural.Active.permission .fixed .all f [] w = some true := rfl
    by_cases e : z.due = 0
    · obtain ⟨o,h,r⟩ := ih {z with excess := z.excess + w.what.units}
      exact ⟨o,by simpa [walk,update,e] using h,by simpa [e,total] using r⟩
    · obtain ⟨o,h,r⟩ := ih (Plural.Passive.credit z w.what.recipient w.what.units)
      exact ⟨o,by simp [walk,update,e,perm,h],by simpa [Plural.Passive.credit,total,Nat.sub_sub] using r⟩

private theorem quiet (f : FileAt) (ws : List Wire) (t p y)
    (due : f.due.through t = true) (openAt : late f (debtor f) p t = false)
    (i : p ∈ f.debt.file.group.holders.ids) (c : Coherent f (scope f ⟨[],ws⟩ t)) :
    Balance.check .fixed .all f ⟨[],ws⟩ t p = some y ↔
      y = answer (f.debt.file.face - total (scope f ⟨[],ws⟩ t).handovers) := by
  obtain ⟨o,h,r⟩ := walk_due f (scope f ⟨[],ws⟩ t).handovers (start f)
  have good : Plural.Active.evaluate .fixed .all f ⟨[],ws⟩ t = some o :=
    (Plural.Active.evaluate_iff ..).mpr ⟨c,(walk_iff ..).mp h⟩
  have dest : Balance.destination f .all ⟨[],ws⟩ t = .choice := rfl
  have filed : Balance.filed f ⟨[],ws⟩ t p = false := rfl
  rw [Balance.check,if_pos ((Parties.member_iff ..).mpr i),good,Option.map,
    Option.some.injEq,Balance.response,r]
  simp [due,openAt,filed,dest,answer,start,eq_comm]

private theorem unique {ws : List Wire} (h : Trace.Admissible ws) :
    Many.Distinct (ws.map Item.uid) := by
  induction h with
  | nil => exact .nil
  | cons a xs _ sep ih =>
    refine .cons ?_ ih
    intro mem
    obtain ⟨w,i,e⟩ := List.mem_map.mp mem
    exact (sep w i).1 e.symm

private theorem measured {d : Dossier} {ws : List Wire}
    (act : d.x.right.b.conduct = .doAct) (raw : Direct d ws) (t : Moment) :
    total (scope (afterFile d) ⟨[],ws⟩ t).handovers = volume (routeToNew d) t ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨dest,give,obj,pos⟩ := raw.2 w (by simp)
    have tail : Direct d ws := by
      refine ⟨?_,fun x i => raw.2 x (by simp [i])⟩
      cases raw.1 with | cons _ _ a _ => exact a
    have e := ih tail
    simp only [scope,Trace.snapshot,afterFile,Outsider.file] at e ⊢
    by_cases a : w.deal = d.x.right.b.deal <;>
      by_cases b : w.time.through t = true <;>
      by_cases k : w.what.forKey = d.x.right.b.key <;>
      simp [List.filter_cons,a,b,k,volume,routeToNew,Bond.direct,act,dest,give,obj,pos,total,e]

private theorem on_file {s : Story} {t j ws} (a : Linked s.d j) (m : Changed s t)
    (raw : Direct s.d ws) :
    Coherent (afterFile s.d) (scope (afterFile s.d) ⟨[],ws⟩ t) := by
  have cap := (PactQuorum.ceiling_iff (joint_projection m a) _).mpr (.inl rfl)
  have ord : Trace.Admissible (scope (afterFile s.d) ⟨[],ws⟩ t).handovers :=
    Trace.ordered_subset (Trace.ordered_subset raw.1 _) _
  refine ⟨((Plural.Active.ceiling_iff ..).mp cap).1,rfl,cap,unique ord,ord,?_⟩
  intro w i
  obtain ⟨snap,k⟩ := List.mem_filter.mp i
  obtain ⟨mem,deal,_⟩ := (Trace.snapshot_iff ..).mp snap
  have key := (beq_iff_eq ..).mp k
  obtain ⟨dest,give,obj,pos⟩ := raw.2 w mem
  rw [dest]
  exact ⟨⟨List.mem_cons.mpr (.inl rfl),(holders ..).mpr (.inl rfl)⟩,
    ⟨deal,key,⟨give.symm,dest.symm,rfl,obj.symm,rfl⟩,pos⟩,.inl rfl⟩



private theorem original {s : Story} {t j p} (a : Linked s.d j) (k : Kept s t)
    (i : p ∈ s.d.xs) (diff : p ≠ s.d.x.move.old) :
    Coherent (account s.d false) ⟨[],[]⟩ := by
  let f := account s.d false
  have mem : p ∈ f.debt.file.group.holders.ids :=
    List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨i,(bne_iff_ne ..).mpr diff⟩))
  have named (x) (h : x ∈ f.debt.file.group.holders.ids) : x ∈ s.d.xs := by
    rcases List.mem_cons.mp h with e|m
    · exact e.symm ▸ k.2.1.1.2.1
    · exact (List.mem_filter.mp m).1
  have frame : Plural.Frame f.debt.file := by
    refine ⟨.cons (fun h => nomatch h) .nil,.cons ?_ (filtered k.2.1.1.1 (· != s.d.x.move.old)),
      ?_,k.1.1.2.2.1⟩
    · intro h
      exact ((bne_iff_ne ..).mp (List.mem_filter.mp h).2) rfl
    · intro x h m
      have eq : x = s.d.x.right.b.debtor := (List.mem_cons.mp h).resolve_right (fun q => nomatch q)
      exact a.2 ((eq.trans k.1.1.2.1.2.2.1) ▸ named x m)
  have act : active f.debt = true := by
    apply (Plural.JointDuty.determined_iff ..).mpr
    exact ⟨frame,⟨_,List.mem_cons.mpr (.inl rfl),p,mem,Ne.symm diff⟩,.inr (.inl rfl)⟩
  have payer : debtor f ∈ f.debt.file.group.payers.ids := List.mem_cons.mpr (.inl rfl)
  refine ⟨act,rfl,?_,.nil,.nil,by simp⟩
  apply (Plural.Active.asInteger ..).mpr
  refine ⟨⟨f.debt.file.face,1⟩,(assigned ..).mpr
    ⟨act,payer,List.mem_cons.mpr (.inl rfl),frame,payer,?_⟩,Nat.mul_one _⟩
  exact .inr ⟨by simp [f,account,Outsider.file,Plural.JointDuty.determined,
    Plural.File.side,Parties.Side.plural],.inl ⟨rfl,rfl⟩⟩

private theorem omit_candidate {d ws} (raw : Direct d ws) :
    transfers d false ⟨[],ws⟩ = ⟨[],[]⟩ := by
  have e : ws.filter (fun w => w.what.recipient != d.x.move.next) = [] := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have tail : Direct d ws := by
        refine ⟨?_,fun x i => raw.2 x (by simp [i])⟩
        cases raw.1 with | cons _ _ a _ => exact a
      simp [List.filter_cons,(raw.2 w (by simp)).1,ih tail]
  simp [transfers,e]




theorem impact_iff {s : Story} {t ws p} (i : p ∈ s.d.xs) (diff : p ≠ s.d.x.move.old)
    (raw : Direct s.d ws) (due : s.d.x.right.terms.due.through t = true)
    (j y) :
    observe s j t ⟨[],ws⟩ p = some y ↔
      Linked s.d j ∧ Outsider.clearTape s.d.x.move ⟨[],ws⟩ t = true ∧
        ((Changed s t ∧ y = answer (s.d.x.right.b.units - volume (routeToNew s.d) t ws)) ∨
         (Kept s t ∧ y = answer s.d.x.right.b.units)) := by
  rw [observe_iff]
  apply and_congr_right
  intro a
  apply and_congr_right
  intro _
  apply or_congr
  · apply and_congr_right
    intro m
    have mem := (holders s.d p).mpr (.inr ⟨i,diff⟩)
    have e := quiet (afterFile s.d) ws t p y due (by rfl) mem (on_file a m raw)
    rw [measured m.1.2.1 raw] at e
    exact (Balance.result .fixed .all (afterFile s.d) ⟨[],ws⟩ t p y).symm.trans e
  · apply and_congr_right
    intro k
    have mem : p ∈ (account s.d false).debt.file.group.holders.ids :=
      List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨i,(bne_iff_ne ..).mpr diff⟩))
    have e := (Balance.result .fixed .all (account s.d false)
      (transfers s.d false ⟨[],ws⟩) t p y).symm
    apply e.trans
    rw [omit_candidate raw]
    exact quiet (account s.d false) [] t p y due rfl mem (original a k i diff)



theorem reduced_iff {s : Story} {t ws p} (i : p ∈ s.d.xs) (diff : p ≠ s.d.x.move.old)
    (raw : Direct s.d ws) (due : s.d.x.right.terms.due.through t = true) (j) :
    (∃ n, n < s.d.x.right.b.units ∧ observe s j t ⟨[],ws⟩ p = some (answer n)) ↔
      Linked s.d j ∧ Outsider.clearTape s.d.x.move ⟨[],ws⟩ t = true ∧
      Changed s t ∧ 0 < volume (routeToNew s.d) t ws := by
  have inj (x y : Nat) (h : answer x = answer y) : x = y := by
    unfold answer at h
    split at h <;> split at h <;> simp_all only [Balance.Answer.ready.injEq,and_true]
  constructor
  · rintro ⟨n,lt,seen⟩
    obtain ⟨a,ok,⟨m,e⟩ | ⟨_,e⟩⟩ := (impact_iff i diff raw due ..).mp seen
    · have r := inj _ _ e
      exact ⟨a,ok,m,by omega⟩
    · exact False.elim ((Nat.ne_of_lt lt) (inj _ _ e))
  · rintro ⟨a,ok,m,pos⟩
    refine ⟨_,Nat.sub_lt m.1.1.2.2.1 pos,(impact_iff i diff raw due ..).mpr ?_⟩
    exact ⟨a,ok,.inl ⟨m,rfl⟩⟩

theorem extinguished_iff {s : Story} {t ws p} (i : p ∈ s.d.xs)
    (diff : p ≠ s.d.x.move.old) (raw : Direct s.d ws)
    (due : s.d.x.right.terms.due.through t = true) (j) :
    observe s j t ⟨[],ws⟩ p = some .closed ↔
      Linked s.d j ∧ Outsider.clearTape s.d.x.move ⟨[],ws⟩ t = true ∧
      Changed s t ∧ s.d.x.right.b.units ≤ volume (routeToNew s.d) t ws := by
  have zero (n) : Balance.Answer.closed = answer n ↔ n = 0 := by
    unfold answer
    split <;> simp_all
  rw [impact_iff i diff raw due,zero,zero,Nat.sub_eq_zero_iff_le]
  have impossible : ¬ (Kept s t ∧ s.d.x.right.b.units = 0) :=
    fun h => (Nat.ne_of_gt h.1.1.1.2.2.1) h.2
  simp only [impossible,or_false]



theorem demanded_iff {s j t l w} (a : Linked s.d j) (c : Changed s t)
    (h : Presented s.d l w t) (p y) :
    observe s j t ⟨[l],[w]⟩ p = some y ↔ Holder s.d p ∧
      y = (if s.d.x.right.b.units ≤ w.what.units then .closed else
        .ready (s.d.x.right.b.units - w.what.units) (l.what.creditor == p) (.only l.what.creditor)) := by
  rw [after_change a c,PactQuorum.payment_iff _ _ _ _ _ _ _ _ _ h,
    and_iff_right (joint_projection c a)]

end Dogma.Cession.Votes.PactConcern
