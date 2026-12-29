import Dogma.LaterReceipts





set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts
open Receipt Later

structure Line where
  event : Key
  amount : Nat
  original : Option Key
  deriving Repr, DecidableEq

structure Sheet where
  number : Key
  deal : Deal
  debt : Key
  sender : Person
  recipient : Person
  time : Moment
  face : Nat
  lines : List Line
  deriving Repr, DecidableEq

structure Ledger where
  file : File
  entries : List Entry
  sheets : List Sheet
  deriving Repr, DecidableEq

def sumLines : List Line → Nat
  | [] => 0
  | l::ls => l.amount + sumLines ls

def matchesRow (f : File) (b : Bond) (s : Sheet) (l : Line) (e : Entry) :=
  b.direct e.paid && e.paid.uid == l.event && e.paid.what.units == l.amount &&
  e.paid.time.through s.time && e.papers.original.map DebtPaper.number == l.original &&
  e.papers.original.all (fun p => f.deal.issue.time.through p.atTime && relates b p e.paid.time)

def Matches (f : File) (b : Bond) (s : Sheet) (l : Line) (e : Entry) :=
  Qualifies b e.paid ∧ e.paid.uid = l.event ∧ e.paid.what.units = l.amount ∧
  e.paid.time.through s.time = true ∧ e.papers.original.map DebtPaper.number = l.original ∧
  ∀ p, e.papers.original = some p → f.deal.issue.time.through p.atTime = true ∧ Issued b p e.paid.time

theorem matches_iff (f b s l e) : matchesRow f b s l e = true ↔ Matches f b s l e := by
  cases k : e.papers.original <;>
    simp [matchesRow,Matches,direct_iff,k,Option.all,issued_iff,and_assoc]

def fits (a : Ledger) (b : Bond) (s : Sheet) :=
  s.deal == b.deal && s.debt == b.key && s.sender == b.creditor && s.recipient == b.debtor &&
  s.time.through a.file.cut && decide (0 < s.face) && sumLines s.lines == s.face &&
  Many.distinct (s.lines.map Line.event) &&
  s.lines.all (fun l => a.entries.any (matchesRow a.file b s l))

def Exact (a : Ledger) (b : Bond) (s : Sheet) :=
  s.deal = b.deal ∧ s.debt = b.key ∧ s.sender = b.creditor ∧ s.recipient = b.debtor ∧
  s.time.through a.file.cut = true ∧ 0 < s.face ∧ sumLines s.lines = s.face ∧
  Many.Distinct (s.lines.map Line.event) ∧
  ∀ l ∈ s.lines, ∃ e ∈ a.entries, Matches a.file b s l e

theorem fits_iff (a b s) : fits a b s = true ↔ Exact a b s := by
  simp [fits,Exact,Many.distinct_iff,List.all_eq_true,List.any_eq_true,matches_iff,and_assoc]

def eligibleSheets (a : Ledger) (b : Bond) := a.sheets.filter (fits a b)

theorem eligible_iff (a b s) : s ∈ eligibleSheets a b ↔ s ∈ a.sheets ∧ Exact a b s := by
  simp [eligibleSheets,List.mem_filter,fits_iff]




def numbers (a : Ledger) (x : Book) :=
  ((a.sheets.filter fun s => s.time.through a.file.cut).map Sheet.number) ++
    Active.paperIDs x.reports

def references (a : Ledger) (b : Bond) :=
  ((eligibleSheets a b).bind Sheet.lines).map Line.event

def register (a : Ledger) : Option Book := do
  let x ← collect a.file a.entries
  if Many.distinct (numbers a x) && Many.distinct (references a x.base) then some x else none

def Sound (a : Ledger) (x : Book) :=
  Recorded a.file a.entries x ∧ Many.Distinct (numbers a x) ∧
  Many.Distinct (references a x.base)

theorem register_iff (a x) : register a = some x ↔ Sound a x := by
  simp only [register,Sound,←collect_iff,←Many.distinct_iff,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨z,h,g⟩
    split at g
    · next t => cases g; exact ⟨h,(Bool.and_eq_true ..).mp t⟩
    · contradiction
  · rintro ⟨h,v,w⟩; exact ⟨x,h,by simp [v,w]⟩

def covered (a : Ledger) (b : Bond) (e : Entry) :=
  (eligibleSheets a b).any fun s => s.lines.any (matchesRow a.file b s · e)

def Certified (a : Ledger) (b : Bond) (e : Entry) :=
  ∃ s ∈ a.sheets, Exact a b s ∧ ∃ l ∈ s.lines, Matches a.file b s l e

theorem covered_iff (a b e) : covered a b e = true ↔ Certified a b e := by
  simp [covered,Certified,List.any_eq_true,eligible_iff,matches_iff,and_assoc]

theorem amount_bound {a x e} (ok : Sound a x) (m : e ∈ a.entries)
    (h : covered a x.base e = true) :
    ∃ s ∈ a.sheets, Exact a x.base s ∧ ∃ l ∈ s.lines,
      e.paid.uid = l.event ∧ e.paid.what.units = l.amount ∧
      ∀ y ∈ a.entries, y.paid.uid = l.event → y.paid = e.paid := by
  obtain ⟨s,i,q,l,j,_,k,t,_⟩ := (covered_iff ..).mp h
  exact ⟨s,i,q,l,j,k,t,fun y z w => unique_payment ok.1 z m (w.trans k.symm)⟩

def pending (v : When) (a : Ledger) (b : Bond) (e : Entry) (r : Report) : Need :=
  let n := Series.now v a.file e r
  {n with signed := n.signed && !covered a b e}

theorem signature_iff {a x e r} (h : Sound a x) (m : (e,r) ∈ a.entries.zip x.reports)
    (v : When) :
    let s := Series.context a.file e r
    (pending v a x.base e r).signed = true ↔
      (Asked s ∨ Mark s a.file.mode ∨ v = .ongoing ∧ LaterRequest s) ∧
      r.seen.signed = false ∧ ¬ Certified a x.base e := by
  obtain ⟨_,_,ys,k⟩ := row h.1.2.1 m
  have req : Required (Series.context a.file e r) a.file.mode r.duty.need := k.2.1
  simp only [pending,Series.now,openDuties,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,req.2.2.2.1,later_iff,or_assoc,and_assoc,Bool.not_eq_true']
  rw [←covered_iff]
  simp

def outstanding (v : When) (a : Ledger) (x : Book) :=
  (a.entries.zip x.reports).any fun p => Series.anyOpen (pending v a x.base p.1 p.2)

def status (v : When) (a : Ledger) (x : Book) : Active.Status :=
  ⟨x.base,(balance x.base a.file.cut (a.entries.map Entry.paid)).openAmount,outstanding v a x⟩

def readAt (v : When) (a : Ledger) := (register a).map (status v a)

def Answer (v : When) (a : Ledger) (s : Active.Status) :=
  ∃ x, Sound a x ∧ s.original = x.base ∧
    Received s.original a.file.cut (a.entries.map Entry.paid) (total a.entries) ∧
    total a.entries + s.left = s.original.units ∧
    (s.confirm = true ↔ ∃ e r, (e,r) ∈ a.entries.zip x.reports ∧
      Series.anyOpen (pending v a x.base e r) = true)

theorem outstanding_iff (v a x) :
    outstanding v a x = true ↔ ∃ e r, (e,r) ∈ a.entries.zip x.reports ∧
      Series.anyOpen (pending v a x.base e r) = true := by
  simp [outstanding,List.any_eq_true]
  constructor
  · rintro ⟨⟨e,r⟩,m,p⟩; exact ⟨e,r,m,p⟩
  · rintro ⟨e,r,m,p⟩; exact ⟨(e,r),m,p⟩

theorem answer_iff (v a s) : readAt v a = some s ↔ Answer v a s := by
  constructor
  · unfold readAt
    cases h : register a with
    | none => simp
    | some x =>
      rintro ⟨⟩
      have ok := (register_iff ..).mp h
      have c := conservation ok.1
      exact ⟨x,ok,rfl,c.1,c.2,outstanding_iff ..⟩
  · rintro ⟨x,h,b,_,n,g⟩
    rw [readAt,(register_iff ..).mpr h]
    have c := (conservation h.1).2
    rw [b] at n
    have eq := Nat.add_left_cancel (c.trans n.symm)
    have z := Bool.eq_iff_iff.mpr ((outstanding_iff ..).trans g.symm)
    cases s
    simp_all only [Option.map,status]




def faces : List Sheet → Nat
  | [] => 0
  | s::ss => s.face + faces ss

theorem sum_append (ls ks) : sumLines (ls ++ ks) = sumLines ls + sumLines ks := by
  induction ls <;> simp [sumLines, *,Nat.add_assoc]

theorem flatten {a b} (ss : List Sheet) (all : ∀ s ∈ ss, Exact a b s) :
    faces ss = sumLines (ss.bind Sheet.lines) ∧
    ∀ l ∈ ss.bind Sheet.lines, ∃ e ∈ a.entries, e.paid.uid = l.event ∧
      e.paid.what.units = l.amount := by
  induction ss with
  | nil => exact ⟨rfl,by simp⟩
  | cons s ss ih =>
    obtain ⟨_,_,_,_,_,_,amt,_,m⟩ := all s (.head _)
    obtain ⟨k,g⟩ := ih (fun t h => all t (.tail _ h))
    rw [show (s::ss).bind Sheet.lines = s.lines ++ ss.bind Sheet.lines from rfl,faces,←amt,k,sum_append]
    refine ⟨rfl,fun l i => ?_⟩
    rcases Joint.append.mp i with j|j
    · obtain ⟨e,u,_,v,w,_⟩ := m l j
      exact ⟨e,u,v,w⟩
    · exact g l j

theorem remove_paid (e : Entry) (es : List Entry) (m : e ∈ es) :
    ∃ rest, total es = e.paid.what.units + total rest ∧
      ∀ y ∈ es, y.paid.uid ≠ e.paid.uid → y ∈ rest := by
  induction es with
  | nil => cases m
  | cons z zs ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨zs,rfl,fun y k h => (List.mem_cons.mp k).resolve_left (by intro eq; cases eq; contradiction)⟩
    obtain ⟨rr,a,g⟩ := ih m
    refine ⟨z::rr,by simp only [total,a]; omega,fun y k h => ?_⟩
    exact List.mem_cons.mpr ((List.mem_cons.mp k).imp_right (fun i => g y i h))

theorem line_bound {ls : List Line} {es : List Entry}
    (ids : Many.Distinct (ls.map Line.event))
    (matchAll : ∀ l ∈ ls, ∃ e ∈ es, e.paid.uid = l.event ∧ e.paid.what.units = l.amount) :
    sumLines ls ≤ total es := by
  induction ls generalizing es with
  | nil => exact Nat.zero_le _
  | cons l ls ih =>
    cases ids with
    | cons sep uniq =>
      obtain ⟨e,m,i,n⟩ := matchAll l (.head _)
      obtain ⟨rest,amt,keep⟩ := remove_paid e es m
      rw [sumLines,amt,n]
      apply Nat.add_le_add_left
      apply ih uniq
      intro t k
      obtain ⟨y,u,j,p⟩ := matchAll t (.tail _ k)
      exact ⟨y,keep y u (fun same => sep (List.mem_map.mpr
        ⟨t,k,j.symm.trans (same.trans i)⟩)),j,p⟩

theorem no_double {a x} (h : Sound a x) :
    faces (eligibleSheets a x.base) ≤ total a.entries := by
  have g := flatten (a:=a) (b:=x.base) (eligibleSheets a x.base)
    (fun _ m => ((eligible_iff ..).mp m).2)
  rw [g.1]
  exact line_bound h.2.2 g.2

theorem plain (f es) : register ⟨f,es,[]⟩ = collect f es := by
  cases h : collect f es with
  | none => simp [register,h]
  | some x =>
    have d := (Many.distinct_iff ..).mpr ((collect_iff ..).mp h).2.2
    simp [register,h,numbers,references,eligibleSheets,d,Many.distinct]

theorem no_sheets (v f es x) :
    outstanding v ⟨f,es,[]⟩ x = Series.outstanding v f es x.reports := by
  simp [outstanding,Series.outstanding,pending,covered,eligibleSheets]

theorem common_later (v f es) (h : Early f es) :
    readAt v ⟨f,es,[]⟩ = Series.inspectAt v f es := by
  rw [readAt,plain]
  simp only [collect,early_same f es h,Series.inspectAt]
  cases atIssue f.part f.deal f.cut <;> cases run f [] es <;>
    simp [bind,Option.bind,status,no_sheets]
  split <;> simp [Option.map,status,no_sheets]

theorem common (f es) (h : Early f es) :
    readAt .atReceipt ⟨f,es,[]⟩ = Active.readAt f es :=
  (common_later _ _ _ h).trans (Series.same f es)

theorem preserves {f es s} (h : Active.readAt f es = some s) :
    readAt .atReceipt ⟨f,es,[]⟩ = some s := by
  obtain ⟨_,_,_,g,_⟩ := (Active.answer_iff ..).mp h
  rw [common f es ((course_iff ..).mp g).2,h]


theorem distinct_join (xs ys : List Key) :
    Many.distinct (xs ++ ys) = true ↔ Many.distinct xs = true ∧
      Many.distinct ys = true ∧ ∀ k ∈ xs, k ∉ ys := by
  induction xs with
  | nil => simp [Many.distinct]
  | cons k ks ih =>
    rw [List.cons_append,Many.distinct,Bool.and_eq_true,ih]
    simp [Many.distinct,Joint.append,and_assoc,and_comm,and_left_comm]

theorem commute (xs ys : List Key) : Many.distinct (xs ++ ys) = Many.distinct (ys ++ xs) := by
  apply Bool.eq_iff_iff.mpr
  rw [distinct_join,distinct_join]
  exact ⟨fun ⟨p,q,g⟩ => ⟨q,p,fun k i j => g k j i⟩,fun ⟨p,q,g⟩ => ⟨q,p,fun k i j => g k j i⟩⟩

theorem swap_register (f es s t) :
    register ⟨f,es,[s,t]⟩ = register ⟨f,es,[t,s]⟩ := by
  cases h : collect f es with
  | none => simp [register,h]
  | some x =>
    have ids : Many.distinct (numbers ⟨f,es,[s,t]⟩ x) = Many.distinct (numbers ⟨f,es,[t,s]⟩ x) := by
      cases u : s.time.through f.cut <;> cases w : t.time.through f.cut <;>
        simp [numbers,List.filter,u,w,Many.distinct]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,not_or,ne_eq]
      have e : decide (s.number = t.number) = decide (t.number = s.number) :=
        Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact eq_comm)
      rw [e]
      exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩⟩
    have refs : Many.distinct (references ⟨f,es,[s,t]⟩ x.base) =
        Many.distinct (references ⟨f,es,[t,s]⟩ x.base) := by
      let test := fits ⟨f,es,[s,t]⟩ x.base
      change Many.distinct ((([s,t].filter test).bind Sheet.lines).map Line.event) =
        Many.distinct ((([t,s].filter test).bind Sheet.lines).map Line.event)
      cases p : test s <;> cases q : test t <;> simp [List.filter,p,q]
      exact commute _ _
    simp only [register,h,bind,Option.bind,ids,refs]

theorem swap (v f es s t) :
    readAt v ⟨f,es,[s,t]⟩ = readAt v ⟨f,es,[t,s]⟩ := by
  have p (b e) : covered ⟨f,es,[s,t]⟩ b e = covered ⟨f,es,[t,s]⟩ b e := by
    apply Bool.eq_iff_iff.mpr
    rw [covered_iff,covered_iff]
    simp only [Certified,Exact,List.mem_cons,List.not_mem_nil,or_false,false_or,or_comm (a:=_ = s)]
  simp only [readAt,swap_register]
  cases register ⟨f,es,[t,s]⟩ <;> simp [Option.map,status,outstanding,pending,p]




def testified (a : Ledger) (b : Bond) (p : Entry × Report) :=
  p.2.seen.signed || covered a b p.1

def amountOf (test : Entry × Report → Bool) : List (Entry × Report) → Nat
  | [] => 0
  | p::ps => (if test p then p.1.paid.what.units else 0) + amountOf test ps

theorem split_amount {f xs es rs} (h : Flow f xs es rs) (test : Entry × Report → Bool) :
    amountOf test (es.zip rs) + amountOf (fun p => !test p) (es.zip rs) = total es := by
  induction h with
  | nil => rfl
  | @cons _ e _ r _ _ _ _ ih =>
    cases g : test (e,r) <;> simp [List.zip,amountOf,total,g] at * <;> omega

theorem both_channels {a x} (h : Sound a x) (v : When) :
    let rows := a.entries.zip x.reports
    amountOf (testified a x.base) rows + amountOf (fun p => !testified a x.base p) rows +
      (status v a x).left = x.base.units := by
  dsimp only
  rw [split_amount h.1.2.1]
  exact (conservation h.1).2

theorem request_iff {a x e r} (ok : Sound a x) (m : (e,r) ∈ a.entries.zip x.reports) :
    r.duty.additional.isSome = true ↔
    ∃ q, e.papers.request = some q ∧ a.file.deal.issue.time.through q.whenAt = true ∧
      q.debt = x.base.key ∧ q.event = e.paid.uid ∧ q.sender = x.base.debtor ∧
      q.recipient = x.base.creditor ∧ q.whenAt.through e.paid.time = true := by
  obtain ⟨_,_,ys,h⟩ := row ok.1.2.1 m
  have base := Option.some.inj (((origin_iff ..).mpr h.1.1).symm.trans
    ((origin_iff ..).mpr ok.1.1))
  have check := (review_iff a.file.part (history a.file ys e) e.papers a.file.mode r.duty).mpr
    ⟨h.1,h.2.1,h.2.2.1⟩
  rw [supporting _ _ _ _ _ check,←base]
  rfl


def bare (p : Item Delivery) : Entry := ⟨p,⟨none,none,false⟩,none⟩

def cashAt (f : File) (ps : List (Item Delivery)) :=
  (Active.readAt f (ps.map bare)).map fun s => (s.original,s.left)

theorem stripped {f xs es rs} (g : Flow f xs es rs) :
    ∃ rr, Course f xs ((es.map Entry.paid).map bare) rr ∧ Active.paperIDs rr = [] := by
  induction g with
  | nil => exact ⟨[],.nil _,rfl⟩
  | @cons xs e es r _rs h _ _ ih =>
    let d := bare e.paid
    have yes := (available f.part (history f xs d) d.papers f.mode).mpr ⟨r.duty.state,h.1⟩
    obtain ⟨rr,g,ids⟩ := ih
    cases q : review f.part (history f xs d) d.papers f.mode with
    | none => rw [q] at yes; contradiction
    | some z =>
      let t := describe (history f xs d) d z
      have step : one f xs d = some t := by simp only [one,q]; rfl
      have time : TimelyReply t ((es.map Entry.paid).map bare) := by
        intro _ v; cases v
      have fresh : Fresh t rr := by
        rintro _ (v|v) <;> cases v
      refine ⟨t::rr,.cons ((one_iff ..).mp step) time fresh g,?_⟩
      exact ids

theorem cash_same {v a s} (out : readAt v a = some s) :
    cashAt a.file (a.entries.map Entry.paid) = some (s.original,s.left) := by
  obtain ⟨x,h,b,paid,amt,_⟩ := (answer_iff ..).mp out
  obtain ⟨rr,g,ids⟩ := stripped h.1.2.1
  let t : Active.Status := ⟨s.original,s.left,rr.any Active.owed⟩
  have keep : ((a.entries.map Entry.paid).map bare).map Entry.paid = a.entries.map Entry.paid := by
    induction a.entries with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,List.map_cons,List.map_cons,ih]; rfl
  have known : Active.readAt a.file ((a.entries.map Entry.paid).map bare) = some t := by
    refine (Active.answer_iff ..).mpr ⟨b.symm ▸ h.1.1,⟨total a.entries,?_,?_⟩,rr,g,?_,?_⟩
    · rw [keep]; exact paid
    · change s.left = s.original.units - total a.entries; omega
    · rw [ids]; exact .nil
    · change rr.any Active.owed = true ↔ _
      simp only [List.any_eq_true,Active.owed_iff]
  rw [cashAt,known]
  rfl

end Dogma.Bilateral.History.Papers.LaterReceipts
