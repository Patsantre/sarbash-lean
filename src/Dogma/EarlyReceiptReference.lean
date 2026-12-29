import Dogma.ReceiptCopiesLaw




set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.EarlyReceiptReference
open Receipt Later




abbrev Citations := List (Key × Key)
abbrev Row := Entry × Report

def precedes (u : Relation) (s t : Moment) :=
  match u with
  | .earlier => s.earlier t
  | .referenceFirst => s.through t



def cited (u : Relation) (cs : Citations) (f : File) (p : Row) (k : Key) (t : Moment) :=
  let s := Series.context f p.1 p.2
  s.request && s.canReturn && decide ((p.1.paid.uid,k) ∈ cs) &&
    p.1.papers.request.any fun a => precedes u a.whenAt t &&
      p.1.papers.original.any fun d => d.number == k && relates s.b d a.whenAt

def Cited (u : Relation) (cs : Citations) (f : File) (p : Row) (k : Key) (t : Moment) :=
  let b := p.2.duty.state.base
  (p.1.paid.uid,k) ∈ cs ∧ p.1.papers.available = true ∧
  ∃ a d, p.1.papers.request = some a ∧ p.1.papers.original = some d ∧
    a.debt = b.key ∧ a.event = p.1.paid.uid ∧ a.sender = b.debtor ∧ a.recipient = b.creditor ∧
    f.deal.issue.time.through a.whenAt = true ∧ a.whenAt.through p.1.paid.time = true ∧
    d.number = k ∧ Issued b d a.whenAt ∧ precedes u a.whenAt t = true

theorem cited_iff (u cs f p k t) : cited u cs f p k t = true ↔ Cited u cs f p k t := by
  simp only [cited,Series.context,History.timely_iff,Bool.and_eq_true,decide_eq_true_eq,
    Cited,Timely,history]
  cases h : p.1.papers.request <;> cases j : p.1.papers.original <;>
    simp [h,j,Option.any,issued_iff,scene,and_assoc]
  constructor
  · rintro ⟨hr,debt,ev,who,dest,byPay,av,mem,pos,num,doc⟩
    exact ⟨mem,av,debt,ev,who,dest,hr,byPay,num,doc,pos⟩
  · rintro ⟨mem,av,debt,ev,who,dest,hr,byPay,num,doc,pos⟩
    exact ⟨hr,debt,ev,who,dest,byPay,av,mem,pos,num,doc⟩



def clearFor (u : Relation) (cs : Citations) (f : File) (r : Report) (tail : List Row) (k : Key) :=
  tail.all fun p =>
    (p.2.mentioned != some k || r.atReply.any fun t =>
      precedes u p.1.paid.time t || cited u cs f p k t) &&
    apart {p.2 with mentioned := none} k

def safe (u : Relation) (cs : Citations) (f : File) (r : Report) (tail : List Row) :=
  r.delivered.all (clearFor u cs f r tail) && r.handed.all (clearFor u cs f r tail)

def Safe (u : Relation) (cs : Citations) (f : File) (r : Report) (tail : List Row) :=
  ∀ k, r.delivered = some k ∨ r.handed = some k →
    ∀ p ∈ tail, (p.2.mentioned = some k → ∃ t, r.atReply = some t ∧
      (precedes u p.1.paid.time t = true ∨ Cited u cs f p k t)) ∧
      p.2.handed ≠ some k ∧ p.2.delivered ≠ some k ∧ p.2.claimed ≠ some k

theorem safe_iff (u cs f r tail) : safe u cs f r tail = true ↔ Safe u cs f r tail := by
  have localTest (k) : clearFor u cs f r tail k = true ↔
      ∀ p ∈ tail, (p.2.mentioned = some k → ∃ t, r.atReply = some t ∧
        (precedes u p.1.paid.time t = true ∨ Cited u cs f p k t)) ∧
        p.2.handed ≠ some k ∧ p.2.delivered ≠ some k ∧ p.2.claimed ≠ some k := by
    have disj (a : Prop) [Decidable a] (b : Prop) : (¬a ∨ b) ↔ (a → b) := by
      by_cases ha : a <;> simp [ha]
    cases h : r.atReply <;>
      simp [clearFor,List.all_eq_true,apart,h,Option.any,cited_iff,disj,and_assoc]
  cases a : r.delivered <;> cases b : r.handed <;>
    simp [safe,Safe,a,b,Option.all,localTest,or_imp,forall_and]


def Pairs (u : Relation) (cs : Citations) (f : File) (rows : List Row) :=
  ∀ pre p tail, rows = pre ++ p :: tail → Safe u cs f p.2 tail

theorem pairs_cons (u cs f p tail) : Pairs u cs f (p :: tail) ↔
    Safe u cs f p.2 tail ∧ Pairs u cs f tail := by
  constructor
  · intro h
    exact ⟨h [] p tail rfl, fun pre q rest w => h (p::pre) q rest (congrArg (p :: ·) w)⟩
  · rintro ⟨hp,ht⟩ (_|⟨q,pre⟩) z rest eq
    · cases eq; exact hp
    · exact ht pre z rest (List.cons.inj eq).2


inductive Rows (f : File) : List (Item Delivery) → List Entry → List Report → Prop where
  | nil (xs) : Rows f xs [] []
  | cons {xs e es r rs} : ReadAt f xs e r → Rows f (xs ++ [e.paid]) es rs →
      Rows f xs (e::es) (r::rs)

def scan (u : Relation) (cs : Citations) (f : File) (xs : List (Item Delivery)) :
    List Entry → Option (List Report)
  | [] => some []
  | e::es => do
    let r ← one f xs e
    let rs ← scan u cs f (xs ++ [e.paid]) es
    if safe u cs f r (es.zip rs) then some (r::rs) else none

theorem scan_iff (u cs f xs es rs) : scan u cs f xs es = some rs ↔
    Rows f xs es rs ∧ Pairs u cs f (es.zip rs) := by
  constructor
  · induction es generalizing xs rs with
    | nil =>
      simp only [scan,Option.some.injEq]
      rintro rfl
      refine ⟨.nil _,?_⟩
      rintro (_|_) p tail eq <;> cases eq
    | cons e es ih =>
      simp only [scan,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
        one_iff,safe_iff]
      rintro ⟨r,h,rr,ok,s,rfl⟩
      obtain ⟨w,k⟩ := ih _ _ ok
      exact ⟨.cons h w,(pairs_cons ..).mpr ⟨s,k⟩⟩
  · rintro ⟨h,k⟩
    induction h with
    | nil => rfl
    | @cons ys e es r rs a _ ih =>
      obtain ⟨j,l⟩ := (pairs_cons u cs f (e,r) (es.zip rs)).mp k
      change Safe u cs f r (es.zip rs) at j
      simp only [scan,(one_iff ..).mpr a,ih l,(safe_iff ..).mpr j,bind,Option.bind,if_true]

def audit (u : Relation) (cs : Citations) (a : Ledger) : Option Book := do
  let b ← atIssue a.file.part a.file.deal a.file.cut
  let rs ← scan u cs a.file [] a.entries
  if a.file.mode.part == .last && a.entries.all (consistent a b) && Many.distinct (sheetIDs a)
    then some ⟨b,rs⟩ else none

def Admissible (u : Relation) (cs : Citations) (a : Ledger) (x : Book) :=
  Origin a.file.part a.file.deal a.file.cut x.base ∧ Rows a.file [] a.entries x.reports ∧
  Pairs u cs a.file (a.entries.zip x.reports) ∧
  a.file.mode.part = .last ∧ (∀ e ∈ a.entries, Agrees a x.base e) ∧ Many.Distinct (sheetIDs a)

theorem audit_iff (u cs a x) : audit u cs a = some x ↔ Admissible u cs a x := by
  simp only [audit,Admissible,bind,Option.bind_eq_some,origin_iff,scan_iff,Defects.if_result,
    Bool.and_eq_true,beq_iff_eq,List.all_eq_true,consistent_iff,Many.distinct_iff,
    Option.some.injEq,and_assoc]
  constructor
  · rintro ⟨b,g,rs,h,w,m,c,s,rfl⟩
    exact ⟨g,h,w,m,c,s⟩
  · rintro ⟨g,h,w,m,c,s⟩
    exact ⟨_,g,_,h,w,m,c,s,rfl⟩

theorem row {f xs es rs} (h : Rows f xs es rs) {p : Row} (m : p ∈ es.zip rs) :
    p.1 ∈ es ∧ ∃ ys, ReadAt f ys p.1 p.2 := by
  induction h with
  | nil => cases m
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl | n
    · exact ⟨.head _,_,a⟩
    · exact ⟨.tail _ (ih n).1,(ih n).2⟩

theorem paired {f xs es rs} (h : Rows f xs es rs) {e} (m : e ∈ es) :
    ∃ r, (e,r) ∈ es.zip rs := by
  induction h with
  | nil => cases m
  | cons _ _ ih =>
    rcases List.mem_cons.mp m with rfl | n
    · exact ⟨_,.head _⟩
    · obtain ⟨r,s⟩ := ih n
      exact ⟨r,.tail _ s⟩

theorem same_number {u cs a x} (h : Admissible u cs a x) {e g d j}
    (m : e ∈ a.entries) (n : g ∈ a.entries)
    (p : e.papers.original = some d) (q : g.papers.original = some j) (s : j.number = d.number) :
    j = d := (h.2.2.2.2.1 e m d p).2.2.2 g n j q s

theorem once {u cs a x} (h : audit u cs a = some x) {pre r tail}
    (place : a.entries.zip x.reports = pre ++ r :: tail) {k} (back : r.2.delivered = some k)
    {p} (mem : p ∈ tail) :
    p.2.handed ≠ some k ∧ p.2.delivered ≠ some k ∧ p.2.claimed ≠ some k :=
  (((audit_iff ..).mp h).2.2.1 pre r tail place k (.inl back) p mem).2



theorem no_second_claim {u cs a x} (h : audit u cs a = some x) {pre r tail}
    (place : a.entries.zip x.reports = pre ++ r :: tail) {k} (back : r.2.delivered = some k)
    {p} (mem : p ∈ tail) {v z} (seen : visible a.file.cut p.1 = some v)
    (written : v.returned = some z) (real : z.original = true) : z.number ≠ k := by
  have m : p ∈ a.entries.zip x.reports := by
    rw [place]; exact List.mem_append_of_mem_right _ (.tail _ mem)
  obtain ⟨_,ys,w⟩ := row ((audit_iff ..).mp h).2.1 m
  intro same
  exact (once h place back mem).2.2 ((assertion _ ys _ _ _ ((one_iff ..).mpr w)).mpr
    ⟨v,seen,z,written,real,same⟩)

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.EarlyReceiptReference
