import EqBLedger
set_option autoImplicit false
namespace Compare.B
open Life Life.Ledger Life.Model


def premises (h : History) (p : Rules) (v : Totals) (last : Bool) : Life.Surety.Premises :=
  let r := debt h p
  {transfer := change r, remaining := some v.left, used := some v.used
   breachOriginal := breached h.asOf v.left r.original (if ordinaryD r then p.breachD else none)
   breachIncoming := breached h.asOf v.left r.incoming p.breachN
   reading := p.reading, observed := .full, endOfDay := last}

theorem premise_fields (h : History) (p : Rules) (b : Book) (last : Bool) :
    facts h p b last = premises h p (readZ b) last := rfl

def Backed (h : History) (p : Rules) (v : Totals) (policy who n : Nat) : Prop :=
  let f := premises h p v false
  ∃ frame contract x m, Life.Surety.validate h f = .ok frame ∧
    (Life.Surety.report h f frame).contract = some contract ∧ contract.issued.id = policy ∧
    side (Life.Surety.report h f frame) who = some x ∧ x.cover.value = some true ∧
    x.covered = some m ∧ min n v.left ≤ m

def Payer (h : History) (p : Rules) (v : Totals) (policy x w n : Nat) : Prop :=
  if x = h.terms.surety then Backed h p v policy w n
  else (debt h p).debtor x = some true ∧
    (x = w ∨ (x = h.terms.incoming ∧ w = h.terms.original ∧ (debt h p).comparison?.isSome = true))



def Permit (t : Terms) (p : Rules) (policy : Nat) (xs : List Event) (e : Event) : Prop :=
  let h : History := ⟨t,e.day,xs⟩
  let v := totals t xs
  match e.fact with
  | .paid x y w n => y = t.creditor ∧ n ≠ 0 ∧ p.funds = .ownExpense ∧
    p.reimbursements.any (fun a => a.payment == e.id) = false ∧
    (debt h p).debtor w = some true ∧ Payer h p v policy x w n
  | .offsetApplied w n => n ≠ 0 ∧ n ≤ v.left ∧
    (debt h p).debtor w = some true ∧ p.offsetBy ≠ .unverified
  | _ => True

theorem nonempty_text {s : String} (ne : s.data.isEmpty = false) : s ≠ "" := by
  intro h; rw [h] at ne; cases ne

theorem qualify_cash {h : History} {p : Rules} {b : Book} {e : Event} {x w n policy : Nat}
    (paid : e.fact = .paid x h.terms.creditor w n)
    (own : p.funds = .ownExpense)
    (marks : p.reimbursements.any (fun a => a.payment == e.id) = false)
    (debtor : (debt h p).debtor w = some true)
    (party : Payer h p (readZ b) policy x w n) :
    ∃ s, qualify p h b e = .cash x s ∧ s ≠ "" := by
  simp only [qualify,paid,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,marks,own,debtor]
  unfold Payer at party
  by_cases hp : x = h.terms.surety
  · rw [if_pos hp] at party
    obtain ⟨v,c,r,m,ok,contract,_,target,cover,cap,bound⟩ := party
    change min n b.remaining ≤ m at bound
    have pos : (x == h.terms.surety) = true := by simp [hp]
    simp only [pos,↓reduceIte,guarantor,Life.Surety.evaluate,premise_fields,ok,contract,
      target,cover,cap,beq_self_eq_true,Option.any,decide_eq_true bound,Bool.and_self,hp]
    exact ⟨_,rfl,nonempty_text rfl⟩
  · rw [if_neg hp] at party
    have neg : (x == h.terms.surety) = false := by simpa using hp
    simp only [neg,party.1,Bool.false_eq_true,↓reduceIte,bne_self_eq_false]
    split
    · exact ⟨_,rfl,nonempty_text rfl⟩
    next nx =>
      have alt : (x == h.terms.incoming && w == h.terms.original && (debt h p).comparison?.isSome)
          = true := by
        rcases party.2 with eq | ⟨a,b,c⟩
        · simp [eq] at nx
        · simp [a,b,c]
      rw [if_pos alt]
      exact ⟨_,rfl,nonempty_text rfl⟩

theorem qualify_offset {h : History} {p : Rules} {b : Book} {e : Event} {w n : Nat}
    (posted : e.fact = .offsetApplied w n)
    (debtor : (debt h p).debtor w = some true)
    (party : p.offsetBy ≠ .unverified) :
    ∃ s, qualify p h b e = .offset (if p.offsetBy = .creditor then h.terms.creditor else w) s ∧ s ≠ "" := by
  cases hp : p.offsetBy
  · contradiction
  · simp only [qualify,posted,debtor,hp,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    exact ⟨_,rfl,nonempty_text rfl⟩
  · simp only [qualify,posted,debtor,hp,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    exact ⟨_,rfl,nonempty_text rfl⟩

theorem step_gate {t : Terms} {b : Book} {e : Event} (row : Timeline.GoodAt t b.events e) :
    gate b e = none := by
  have nid : e.id ∉ b.ids := by
    intro mem
    obtain ⟨x,m,eq⟩ := List.mem_map.mp mem
    exact row.fresh _ m eq
  have empty : b.entries.isEmpty = true ↔ b.events = [] := by
    unfold Book.events
    cases b.entries <;> simp [List.isEmpty]
  have ord : b.events.all (fun x => before x e) = true := List.all_eq_true.mpr row.ordered
  simp only [gate,if_neg nid,empty,row.start,ord,↓reduceIte]
  split <;> simp_all

theorem ready_cash {t : Terms} {e : Event} {p : Rules} {b : Book} {x w n : Nat}
    (paid : e.fact = .paid x t.creditor w n) (row : Timeline.GoodAt t b.events e)
    (pos : n ≠ 0) {s : String} (ne : s ≠ "")
    (qual : qualify p (priorHistory t b e) b e = .cash x s) :
    ∃ v, step t (qualify p) b e = .ok v := by
  have names := row.named
  rw [paid] at names
  obtain ⟨nx,_,nw,diff⟩ := names
  change debtorRole t w = true at nw
  have kx : known t x = true := by
    change (Timeline.nonCreditor t x || x == t.creditor) = true
    simp [nx]
  have kw : known t w = true := by simp [known,nw]
  have role : ∃ r, roleOf t x = some r := by
    simp [Timeline.nonCreditor,Timeline.debtorRole] at nx
    unfold roleOf
    split
    · exact ⟨_,rfl⟩
    split
    · exact ⟨_,rfl⟩
    split
    · exact ⟨_,rfl⟩
    rcases nx with (a | a) | a <;> contradiction
  obtain ⟨r,hr⟩ := role
  have kc : known t t.creditor = true := by simp [known]
  simp [step,step_gate row,classify,paid,qual,classifyPayment,pos,kx,kw,nw,hr,kc,
    diff,bind,Except.bind,pure,Except.pure,checkFlow,Line.motive,ne]

theorem ready_one {t : Terms} {p : Rules} {policy : Nat} {e : Event} {b : Book}
    (row : Timeline.GoodAt t b.events e)
    (data : readZ b = totals t b.events)
    (ok : Permit t p policy b.events e) :
    ∃ v, step t (qualify p) b e = .ok v := by
  cases he : e.fact <;> try
    (simp [step,step_gate row,classify,he,checkFlow,Line.motive]; done)
  case paid x y w n =>
    simp only [Permit,he,← data] at ok
    obtain ⟨rfl,pos,own,marks,owes,party⟩ := ok
    obtain ⟨s,qual,ne⟩ := qualify_cash (h := priorHistory t b e) (b := b) he own marks owes party
    exact ready_cash he row pos ne qual
  case offsetApplied w n =>
    simp only [Permit,he,← data] at ok
    obtain ⟨pos,bound,owes,party⟩ := ok
    have names := row.named
    rw [he] at names
    change debtorRole t w = true at names
    change n ≤ b.remaining at bound
    obtain ⟨s,qual,ne⟩ := qualify_offset (h := priorHistory t b e) (b := b) he owes party
    have fits : ((if p.offsetBy = .creditor then t.creditor else w) != t.creditor &&
        (if p.offsetBy = .creditor then t.creditor else w) != w) = false := by
      split <;> simp
    simp only [step,step_gate row,classify,he,qual,classifyOffset,pos,names,fits,
      show (priorHistory t b e).terms = t from rfl,Nat.not_lt_of_le bound,
      Bool.not_true,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure]
    simp [checkFlow,Line.motive,ne]


def Allowed (t : Terms) (p : Rules) (policy : Nat) (xs : List Event) : Prop :=
  ∀ prev e rest, xs = prev ++ e :: rest → Permit t p policy prev e

theorem ready_all {t : Terms} {p : Rules} {policy : Nat} {xs : List Event}
    (valid : Timeline.Valid t xs) (permits : Allowed t p policy xs) :
    ∃ b, run t (qualify p) (.initial t) xs = .ok b ∧ readZ b = totals t xs := by
  have go (ys : List Event) (b : Book) (seq : xs = b.events ++ ys)
      (val : readZ b = totals t b.events) :
      ∃ v, run t (qualify p) b ys = .ok v ∧ readZ v = totals t xs := by
    induction ys generalizing b with
    | nil => exact ⟨b,rfl,by simpa [seq] using val⟩
    | cons e es ih =>
      obtain ⟨u,hs⟩ := ready_one (valid.atRow b.events e es seq) val (permits _ _ _ seq)
      have hv := z_step valid.distinct hs
      have events : u.events = b.events ++ [e] := by
        obtain ⟨_,_,_,_,rfl⟩ := step_ok hs; exact events_post _ _ _
      obtain ⟨v,runV,vv⟩ := ih u (by rw [events,List.append_assoc]; exact seq)
        (by rw [events,totals_next,hv,val])
      exact ⟨v,by rw [run,hs]; exact runV,vv⟩
  exact go xs (.initial t) rfl rfl

theorem check_slice {h : History} (can : Timeline.Canonical h) :
    checkSlice h (some h.asOf) = none := by
  have distinctB : distinct h.terms = true := by
    have dist := can.valid.distinct
    simpa [distinct,Timeline.Distinct,and_assoc] using dist
  have ne : h.events.isEmpty = false := by
    have nonempty := can.valid.nonempty
    cases he : h.events
    · contradiction
    · rfl
  have absent (xs : List Event) (sub : ∀ e ∈ xs, e ∈ h.events) :
      xs.find? (fun e => e.debt != h.terms.debt || h.asOf < e.day) = none := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have m := sub x (by simp)
      have tail := ih (fun y mem => sub y (by simp [mem]))
      simp [List.find?_cons,can.valid.debt m,Nat.not_lt_of_le (can.horizon _ m),tail]
  simp [checkSlice,distinctB,ne,absent h.events (fun _ m => m),Option.any]



def OtherChecks (h : History) (p : Rules) : Prop :=
  let f := premises h p (totals h.terms h.events) true
  ∃ v c, Life.Surety.validate h f = .ok v ∧ inspect h p (Life.Surety.report h f v) = .ok c

theorem without_call {h : History} {p : Rules} {v : Life.Surety.Frame}
    (frame : Life.Surety.validate h (premises h p (totals h.terms h.events) true) = .ok v)
    (primary : checkPrimary h p (Life.Surety.report h (premises h p (totals h.terms h.events) true) v)
       = none)
    (absent : v.callSent = none) : OtherChecks h p := by
  refine ⟨v,none,frame,?_⟩
  unfold inspect
  rw [primary]
  simp [Life.Surety.report,absent]

structure Ready (i : Input) (policy : Nat) : Prop where
  valid : Timeline.Valid i.raw.terms i.raw.events
  opened : visible i.raw ≠ []
  complete : observed i = true
  marks : markFaults i.raw.terms i.rules (visible i.raw) = none
  transfer : transferFault (debt (Timeline.project i.raw) i.rules) = none
  payments : Allowed i.raw.terms i.rules policy (visible i.raw)
  other : OtherChecks (Timeline.project i.raw) i.rules

theorem ready_success {i : Input} {policy : Nat} (ok : Ready i policy) :
    Model.Admissible i ∧ ∃ a, Model.evaluate i = .ok a := by
  have prepared := (Timeline.prepare_iff i.raw (Timeline.project i.raw)).mpr
    ⟨ok.valid,ok.opened,rfl⟩
  have can := Timeline.prepared prepared
  obtain ⟨b,runB,vals⟩ := ready_all can.valid ok.payments
  obtain ⟨v,c,hv,hc⟩ := ok.other
  have good : Model.Admissible i := by
    refine ⟨ok.valid,ok.opened,ok.complete,ok.marks,ok.transfer,check_slice can,
      b,v,c,(steps_iff _ _ _ _ _).mpr runB,?_,?_⟩
    · rw [premise_fields,vals]; exact hv
    · rw [premise_fields,vals]; exact hc
  exact ⟨good,(success_iff _).mpr good⟩

end Compare.B
