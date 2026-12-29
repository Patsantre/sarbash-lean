import Dogma.TariffSequenceClaims




set_option autoImplicit false
namespace Dogma.Cession.TariffSequence
open Bank Bank.Price TransferTariff



def flow (f : File) (t : Moment) : TransferTariff.Account :=
  let one := capital f + baseline f
  let gross := principal f + billed f
  let got := receipts f t
  ⟨kept f - f.first.old.credit.amount, total portion (steps f) - total paidPart (steps f),
   one, gross, got, (gross : Int) - got, gross - (one + got)⟩

def Flow (f : File) (t : Moment) (a : TransferTariff.Account) :=
  a.dueOld = 0 ∧ a.dueBuyer = 0 ∧
  a.unsplit = capital f + baseline f ∧ a.gross = capital f + billed f ∧
  a.paid = (deposits f t).foldr (fun e n => e.what.units + n) 0 ∧
  a.net + a.paid = (a.gross : Int) ∧
  ((a.net ≤ a.unsplit ∧ a.burden = 0) ∨
   (a.net > a.unsplit ∧ a.net = (a.unsplit : Int) + a.burden))

theorem flow_iff {f t} (ok : Valid f t) (a) : flow f t = a ↔ Flow f t a := by
  obtain ⟨_,_,_,_,old,_⟩ := recipients_paid ok
  obtain ⟨parts,sum⟩ := principal_eq ok
  cases a
  simp only [flow, TransferTariff.Account.mk.injEq, Flow, old, parts, sum, ← (count_once ok).2.1]
  omega


structure Confirmation where
  move : Move
  holder : Person
  number : Key
  time : Moment

def checked (cs : List Confirmation) (h : Story) :=
  cs.any fun c => c.move == h.x.m && c.holder == h.x.m.next && c.number == h.x.current &&
    h.x.m.date.through c.time && c.time.earlier h.buyer.wire.ordered

def Confirmed (cs : List Confirmation) (h : Story) :=
  ∃ c ∈ cs, c.move = h.x.m ∧ c.holder = h.x.m.next ∧ c.number = h.x.current ∧
    h.x.m.date.through c.time = true ∧ c.time.earlier h.buyer.wire.ordered = true

theorem checked_iff (cs h) : checked cs h = true ↔ Confirmed cs h := by
  simp [checked, Confirmed, List.any_eq_true, and_assoc]

def work (f : File) := (payments f).length - 1
def exposure (f : File) (cs : List Confirmation) :=
  total (fun h => if checked cs h then 0 else 1) (steps f)
def verifiedCount (f : File) (cs : List Confirmation) :=
  total (fun h => if checked cs h then 1 else 0) (steps f)

theorem operations (f cs) :
    work f + 1 = (recipients f).length ∧ work f = f.more.length + 1 ∧
    exposure f cs + verifiedCount f cs = work f := by
  have w : work f = (steps f).length := by simp [work, payments]
  rw [w]
  refine ⟨by simp [recipients], by simp [steps,tail], ?_⟩
  unfold exposure verifiedCount
  generalize steps f = hs
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [total, total, List.length_cons]
    cases checked cs h <;> simp <;> omega

theorem risk_zero_iff (f cs) :
    exposure f cs = 0 ↔ ∀ h ∈ steps f, Confirmed cs h := by
  unfold exposure
  generalize steps f = hs
  induction hs with
  | nil => simp [total]
  | cons h hs ih =>
    rw [total, List.forall_mem_cons, ← ih, ← checked_iff]
    cases checked cs h <;> simp <;> omega




def stale (h : Story) : Pair.Line :=
  {h.buyer with wire := {h.buyer.wire with number := h.x.former}}

theorem risk_iff {f t} (ok : Valid f t) (cs) :
    0 < exposure f cs ↔ ∃ h ∈ steps f, ¬ Confirmed cs h ∧
      owner h.x h.buyer.credit.number = some h.x.m.next ∧
      owner h.x (stale h).wire.number = some h.x.m.old ∧ h.x.m.old ≠ h.x.m.next ∧
      settled h t (stale h) h.x.current (portion h) = false := by
  rw [Nat.pos_iff_ne_zero, Ne, risk_zero_iff]
  constructor
  · intro no
    obtain ⟨h,m,n⟩ := Classical.not_forall.mp no |>.imp (fun _ e => not_imp.mp e)
    have ht := every_title ok.1.1 h m
    have dif := ht.2.2.1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,mat,_⟩ := ht
    refine ⟨h,m,n,((recipients_paid ok).2.2.2.2.2 h m).2.1,
      (account _ _ _ dif).mpr (.inl ⟨rfl,rfl⟩), mat.2.2.2.2.1, ?_⟩
    simp [settled, stale, dif]
  · rintro ⟨h,m,n,_⟩ all
    exact n (all h m)

structure Result where
  cash : TransferTariff.Account
  claims : List Entry
  extraOrders : Nat
  unchecked : Nat
  deriving Repr, DecidableEq

def calculate (f : File) (v : Cost.Reading) (t : Moment) (cs : List Confirmation) : Result :=
  ⟨flow f t, ledger f v t, work f, exposure f cs⟩

def evaluate (f : File) (v : Cost.Reading) (t : Moment) (cs : List Confirmation) :=
  if check f t then some (calculate f v t cs) else none

def Answer (f : File) (v : Cost.Reading) (t : Moment) (cs : List Confirmation) (z : Result) :=
  Valid f t ∧ Flow f t z.cash ∧ Statements f v t z.claims ∧
  z.extraOrders + 1 = (recipients f).length ∧ z.unchecked + verifiedCount f cs = z.extraOrders

theorem evaluate_iff (f v t cs z) : evaluate f v t cs = some z ↔ Answer f v t cs z := by
  by_cases ok : Valid f t
  · cases z
    obtain ⟨a,_,b⟩ := operations f cs
    simp only [evaluate, (check_iff ..).mpr ok, if_true, Option.some.injEq, calculate,
      Result.mk.injEq, Answer, ok, true_and, flow_iff ok, ledger_iff ok]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    omega
  · simp [evaluate, check_iff, Answer, ok]

theorem exists_iff (f v t cs) :
    (∃ z, evaluate f v t cs = some z) ↔ Valid f t := by
  constructor
  · rintro ⟨z,ok⟩
    exact ((evaluate_iff ..).mp ok).1
  · intro ok
    exact ⟨calculate f v t cs, by rw [evaluate, (check_iff ..).mpr ok, if_pos rfl]⟩


theorem same_cash (f t v w cs ds) :
    (evaluate f v t cs).map (fun z => (z.cash, z.extraOrders)) =
    (evaluate f w t ds).map (fun z => (z.cash, z.extraOrders)) := by
  cases e : check f t <;> simp [evaluate,e,calculate]

theorem boundary {f v t cs z} (ok : evaluate f v t cs = some z) :
    (z.cash.net = z.cash.unsplit ↔ billed f = baseline f + receipts f t) ∧
    (z.cash.net ≤ z.cash.unsplit ↔ billed f ≤ baseline f + receipts f t) ∧
    (z.cash.net < z.cash.unsplit ↔ billed f < baseline f + receipts f t) ∧
    (z.cash.net > z.cash.unsplit ↔ baseline f + receipts f t < billed f) ∧
    z.cash.burden = billed f - baseline f - receipts f t := by
  obtain ⟨valid,⟨_,_,a,b,c,d,e⟩,_⟩ := (evaluate_iff ..).mp ok
  rw [← (count_once valid).2.1] at c
  omega

theorem equal_iff (f v t cs) :
    (∃ z, evaluate f v t cs = some z ∧ z.cash.net = z.cash.unsplit) ↔
    Valid f t ∧ billed f = baseline f + receipts f t := by
  constructor
  · rintro ⟨z,ok,eq⟩
    exact ⟨((evaluate_iff ..).mp ok).1, (boundary ok).1.mp eq⟩
  · rintro ⟨a,b⟩
    obtain ⟨z,ok⟩ := (exists_iff f v t cs).mpr a
    exact ⟨z,ok,(boundary ok).1.mpr b⟩



theorem effort_only_iff (f v t cs) :
    (∃ z, evaluate f v t cs = some z ∧ z.cash.net = z.cash.unsplit ∧
      0 < z.extraOrders ∧ z.unchecked = 0) ↔
    Valid f t ∧ billed f = baseline f + receipts f t ∧
      ∀ h ∈ steps f, Confirmed cs h := by
  rw [← risk_zero_iff, ← and_assoc, ← equal_iff f v t cs]
  have measured {z} (ok : evaluate f v t cs = some z) :
      0 < z.extraOrders ∧ z.unchecked = exposure f cs := by
    have valid := ((evaluate_iff ..).mp ok).1
    rw [evaluate, if_pos ((check_iff ..).mpr valid)] at ok
    cases ok
    exact ⟨show 0 < work f by rw [(operations f cs).2.1]; omega, rfl⟩
  constructor
  · rintro ⟨z,ok,eq,_,zero⟩
    exact ⟨⟨z,ok,eq⟩,(measured ok).2.symm.trans zero⟩
  · rintro ⟨⟨z,ok,eq⟩,zero⟩
    exact ⟨z,ok,eq,(measured ok).1,(measured ok).2.trans zero⟩




theorem fully_paid {f v t cs z} (ok : evaluate f v t cs = some z)
    (done : ∀ e ∈ z.claims, Exact e) :
    receipts f t = qualified f v ∧
    (z.cash.net = z.cash.unsplit ↔ baseline f ≤ billed f ∧ AllCosts f v) ∧
    (z.cash.net ≤ z.cash.unsplit ↔ AllCosts f v) ∧
    (z.cash.net > z.cash.unsplit ↔ ¬ AllCosts f v) := by
  have eq := exact_total ((evaluate_iff ..).mp ok).2.2.1 done
  obtain ⟨a,b,_,c,_⟩ := boundary ok
  obtain ⟨d,e⟩ := one_price f v
  rw [a,b,c,eq,← e]
  omega


def quoted (h : Story) := amount h.buyer.tariff h.banks.now

theorem tariff_line {h t l k n} (ok : Settled h t l k n) :
    h.banks.former = h.x.former ∧ h.banks.current = h.x.current ∧
    ∃ b, whereTo h.banks k = some b ∧ amount l.tariff b = l.invoice.charged := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,num,_,app,_,_,_,_,price,_⟩ := ok
  rw [num] at price
  exact ⟨app.2.2.2.1,app.2.2.2.2.1,price⟩

theorem rates {f t} (ok : Valid f t) :
    billed f = amount f.first.old.tariff f.first.banks.was + total quoted (steps f) := by
  obtain ⟨k,_,b,e,p⟩ := tariff_line ok.2.2.2.2.2.2.1
  simp [whereTo,k] at e
  have eq : total charge (steps f) = total quoted (steps f) := by
    apply total_eq
    intro h m
    obtain ⟨_,_,_,_,_,a,_⟩ := lines ok h m
    obtain ⟨x,y,d,w,q⟩ := tariff_line a
    have dif := (every_title ok.1.1 h m).2.2.1
    simp [whereTo,x,y,Ne.symm dif] at w
    rw [charge, quoted, ← q, ← w]
  rw [← eq, steps, total, billed, fees, ← p, ← e, Nat.add_assoc]
  rfl

theorem tariff_iff {f v t cs z} (ok : evaluate f v t cs = some z) :
    z.cash.net = z.cash.unsplit ↔
    amount f.first.old.tariff f.first.banks.was + total quoted (steps f) =
    amount f.first.whole f.first.banks.was + receipts f t := by
  rw [(boundary ok).1, rates ((evaluate_iff ..).mp ok).1]
  rfl



theorem pair_projection {h v t cs z} (ok : evaluate ⟨h,[]⟩ v t cs = some z) :
    ∃ r, TransferTariff.run h v t = some r ∧ z.cash = r.account ∧
      z.claims = [⟨r.ground,r.claim⟩] ∧ z.extraOrders = 1 := by
  have valid := ((evaluate_iff ..).mp ok).1
  have ht := every_title valid.1.1 h (List.mem_cons_self ..)
  obtain ⟨_,_,_,_,_,line,hr⟩ := lines valid h (List.mem_cons_self ..)
  have old := valid.2.2.2.2.2.2.1
  have ord := (Trace.ordered_iff ..).mpr valid.2.2.1
  simp [events, moves, steps, tail, payments, stamps, Trace.ordered, and_assoc] at ord
  have w : Wires h t (issued h) := by
    obtain ⟨a,_,b,_,c,_,d,_,e,u,g,_,i,_,j,vv,k,_,l,w⟩ := ord
    refine ⟨?_,u,vv,w,valid.2.2.2.2.2.1,old,line⟩
    · rw [← Many.distinct_iff]
      simp [TransferTariff.ids, Many.distinct, and_assoc]
      exact ⟨a,b,c,d,e,g,i,j,k,l⟩
  refine ⟨TransferTariff.report h v t (issued h), ?_, ?_⟩
  · simp [run, (transfer_iff ..).mpr ht, (wires_iff ..).mpr w, (verified_iff ..).mpr hr, TransferTariff.report]
  · rw [evaluate, if_pos ((check_iff ..).mpr valid)] at ok
    cases ok
    exact ⟨rfl,rfl,rfl⟩


theorem trace_keys {α : Type} {xs : List (Item α)} (ok : Trace.Admissible xs) :
    Many.Distinct (xs.map Item.uid) ∧ Many.Distinct (xs.map Item.time) := by
  induction ok with
  | nil => exact ⟨.nil,.nil⟩
  | cons a xs _ sep ih =>
    refine ⟨.cons ?_ ih.1,.cons ?_ ih.2⟩
    · intro mem
      obtain ⟨y,m,e⟩ := List.mem_map.mp mem
      exact (sep y m).1 e.symm
    · intro mem
      obtain ⟨y,m,e⟩ := List.mem_map.mp mem
      have lt := (sep y m).2
      rw [e] at lt
      omega

theorem separate {α : Type} {xs ys : List α} (a : Many.Distinct xs) (b : Many.Distinct ys)
    (no : ∀ y ∈ ys, y ∉ xs) : Many.Distinct (xs ++ ys) := by
  have either (x : α) (us : List α) : x ∈ us ++ ys → x ∈ us ∨ x ∈ ys := by
    induction us with
    | nil => exact fun h => .inr h
    | cons u us ih =>
      rw [List.cons_append, List.mem_cons, List.mem_cons, or_assoc]
      exact Or.imp_right ih
  induction a with
  | nil => exact b
  | @cons x xs absent _ ih =>
    refine .cons ?_ (ih fun y m w => no y m (List.mem_cons_of_mem _ w))
    intro p
    rcases either x xs p with old|new
    · exact absent old
    · exact no x new (List.mem_cons_self ..)



theorem pair_valid {h v t r} (ok : TransferTariff.run h v t = some r) : Valid ⟨h,[]⟩ t := by
  obtain ⟨ht,hw,hr,_⟩ := (TransferTariff.run_iff ..).mp ok
  have dif := ht.2.2.1
  have lt := ht.2.2.2.2.1
  have title := ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,mat,_,_,_,_,_,split⟩ := ht
  have cap := Nat.min_eq_right (Nat.le_of_lt lt)
  rw [← split_iff] at split
  simp only [stage,count,cap] at split
  have eq : issued h = r.rights := split
  rw [← eq] at title hw
  obtain ⟨ids,u,w,z,rate,old,line⟩ := hw
  have ev : Trace.Admissible (events ⟨h,[]⟩) := by
    obtain ⟨_,_,_,start,_⟩ := old
    have ab := Moment.trans start u
    have ac := Moment.trans ab w
    have ad := Moment.trans ac z
    have bc := Moment.trans u w
    have bd := Moment.trans bc z
    have cd := Moment.trans w z
    rw [← Many.distinct_iff] at ids
    simp [TransferTariff.ids, Many.distinct, and_assoc] at ids
    rw [← Trace.ordered_iff]
    simp [events, moves, steps, tail, payments, stamps, Trace.ordered,
      start,u,w,z,ab,ac,ad,bc,bd,cd,and_assoc]
    exact ids
  have dep : deposits ⟨h,[]⟩ t = byDate h.refunds t := by
    simp [deposits,steps,tail]
  refine ⟨⟨⟨rfl,title,True.intro⟩,?_,?_⟩,?_,ev,?_,?_,rate,old,?_⟩
  · rw [← Trace.ordered_iff]
    rfl
  · rw [← Many.distinct_iff]
    simp [recipients,steps,tail,Many.distinct]
    exact mat.2.2.2.2.1
  · rw [← Many.distinct_iff]
    simp [numbers,steps,tail,Many.distinct,dif]
  · rw [keys,dep]
    apply separate (trace_keys ev).1 (trace_keys hr.1).1
    intro i mem
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp mem
    exact (hr.2 e m).1
  · rw [times,dep]
    apply separate (trace_keys ev).2 (trace_keys hr.1).2
    intro i mem
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,p,a,b,c,d,_⟩ := hr.2 e m
    have ne : e.time ≠ h.x.m.date := by
      intro x
      rw [x,Moment.before_iff] at p
      omega
    simp [events, moves, steps, tail, payments, stamps,ne,a,b,c,d]
  · simp only [steps,tail,List.map_nil,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    exact ⟨rfl,rfl,rfl,rfl,rfl,line,hr⟩

theorem pair_iff (h v t cs z) :
    evaluate ⟨h,[]⟩ v t cs = some z ↔
    ∃ r, TransferTariff.run h v t = some r ∧ z.cash = r.account ∧
      z.claims = [⟨r.ground,r.claim⟩] ∧ z.extraOrders = 1 ∧
      z.unchecked = exposure ⟨h,[]⟩ cs := by
  have count {f y} (p : evaluate f v t cs = some y) : y.unchecked = exposure f cs := by
    unfold evaluate at p
    split at p
    · cases p; rfl
    · contradiction
  constructor
  · intro p
    obtain ⟨r,ok,a,b,c⟩ := pair_projection p
    exact ⟨r,ok,a,b,c,count p⟩
  · rintro ⟨r,ok,a,b,c,d⟩
    obtain ⟨y,p⟩ := (exists_iff _ v _ cs).mpr (pair_valid ok)
    obtain ⟨s,hs,x,l,o⟩ := pair_projection p
    have same := Option.some.inj (hs.symm.trans ok)
    subst s
    have k := count p
    rw [p,Option.some.injEq]
    cases y; cases z
    simp only [Result.mk.injEq]
    exact ⟨x.trans a.symm, l.trans b.symm, o.trans c.symm, k.trans d.symm⟩

end Dogma.Cession.TariffSequence
