import Dogma.EarlyReceiptReferenceLaw




set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.EarlyReceiptReference
open Receipt Later

private def previous (u : Relation) (f : File) (xs : List (Item Delivery))
    (es : List Entry) (rs : List Report) :=
  match u with
  | .earlier => Ordered.Flow f xs es rs
  | .referenceFirst => ByPosition.Flow f xs es rs

private theorem previous_cons (u f xs e es r rs) :
    previous u f xs (e::es) (r::rs) ↔ ReadAt f xs e r ∧
      Safe u [] f r (es.zip rs) ∧ previous u f (xs ++ [e.paid]) es rs := by
  cases u <;> constructor
  · intro h
    cases h with
    | cons a b c => exact ⟨a,by simpa [Safe,Ordered.Safe,Cited,precedes] using b,c⟩
  · rintro ⟨a,b,c⟩
    exact Ordered.Flow.cons a (by simpa [Safe,Ordered.Safe,Cited,precedes] using b) c
  · intro h
    cases h with
    | cons a b c => exact ⟨a,by simpa [Safe,ByPosition.Safe,Cited,precedes] using b,c⟩
  · rintro ⟨a,b,c⟩
    exact ByPosition.Flow.cons a (by simpa [Safe,ByPosition.Safe,Cited,precedes] using b) c

private theorem previous_iff (u f xs es rs) :
    previous u f xs es rs ↔ Rows f xs es rs ∧ Pairs u [] f (es.zip rs) := by
  constructor
  · induction es generalizing xs rs with
    | nil =>
      intro h
      cases u <;> cases h <;> refine ⟨.nil _,?_⟩ <;> rintro (_|_) p tail eq <;> cases eq
    | cons e es ih =>
      cases rs with
      | nil => intro h; cases u <;> cases h
      | cons r rs =>
        rw [previous_cons]
        rintro ⟨a,b,c⟩
        obtain ⟨w,k⟩ := ih _ _ c
        exact ⟨.cons a w,(pairs_cons ..).mpr ⟨b,k⟩⟩
  · rintro ⟨h,k⟩
    induction h with
    | nil =>
      cases u
      · exact Ordered.Flow.nil _
      · exact ByPosition.Flow.nil _
    | cons a _ ih =>
      obtain ⟨b,c⟩ := (pairs_cons ..).mp k
      exact (previous_cons ..).mpr ⟨a,b,ih c⟩


theorem empty (u a) : audit u [] a = Copies.audit u a := by
  have same (x) : audit u [] a = some x ↔ Copies.audit u a = some x := by
    have k : Copies.HistoryFor u a x.reports ↔
        Rows a.file [] a.entries x.reports ∧ Pairs u [] a.file (a.entries.zip x.reports) :=
      previous_iff u a.file [] a.entries x.reports
    simp only [audit_iff,Copies.audit_iff,Admissible,Copies.RecordedAt,k,and_assoc]
  cases h : audit u [] a with
  | some x => exact ((same x).mp h).symm
  | none =>
    cases g : Copies.audit u a with
    | none => rfl
    | some x => have r := (same x).mpr g; rw [h] at r; contradiction

theorem extendsCopies {u a x} (ok : Copies.audit u a = some x) (cs : Citations) :
    audit u cs a = some x := by
  rw [← empty] at ok
  obtain ⟨b,w,order,rest⟩ := (audit_iff ..).mp ok
  refine (audit_iff ..).mpr ⟨b,w,?_,rest⟩
  intro pre r tail split k physical p mem
  obtain ⟨use,onceOnly⟩ := order pre r tail split k physical p mem
  refine ⟨fun named => ?_,onceOnly⟩
  obtain ⟨t,q,time|no⟩ := use named
  · exact ⟨t,q,.inl time⟩
  · cases no.1



def Gap (u : Relation) (rows : List Row) :=
  ∃ pre r tail, rows = pre ++ r :: tail ∧
    ∃ k p t, r.2.delivered = some k ∧ p ∈ tail ∧ p.2.mentioned = some k ∧
      r.2.atReply = some t ∧ precedes u p.1.paid.time t = false

theorem old_iff (u cs a x) : Copies.audit u a = some x ↔
    audit u cs a = some x ∧ ¬ Gap u (a.entries.zip x.reports) := by
  constructor
  · intro h
    refine ⟨extendsCopies h cs,?_⟩
    rw [← empty] at h
    rintro ⟨pre,r,tail,split,k,p,t,g,m,n,badTime,late⟩
    obtain ⟨s,z,ord|c⟩ :=
      (((audit_iff ..).mp h).2.2.1 pre r tail split k (.inl g) p m).1 n
    · cases Option.some.inj (z.symm.trans badTime)
      rw [late] at ord
      contradiction
    · cases c.1
  · rintro ⟨h,no⟩
    rw [← empty,audit_iff]
    obtain ⟨b,w,order,rest⟩ := (audit_iff ..).mp h
    refine ⟨b,w,?_,rest⟩
    intro pre r tail split k physical p mem
    obtain ⟨use,onceOnly⟩ := order pre r tail split k physical p mem
    refine ⟨fun named => ?_,onceOnly⟩
    obtain ⟨t,time,_⟩ := use named
    refine ⟨t,time,.inl ?_⟩
    have delivered : r.2.delivered = some k := by
      rcases physical with d|d
      · exact d
      · have hr : r ∈ a.entries.zip x.reports := by
          rw [split]; exact List.mem_append_of_mem_right _ (.head _)
        obtain ⟨_,ys,fact⟩ := row w hr
        exact handDelivered _ ys _ _ _ ((one_iff ..).mpr fact) d
    cases e : precedes u p.1.paid.time t with
    | true => rfl
    | false => exact (no ⟨pre,r,tail,split,k,p,t,delivered,mem,named,time,e⟩).elim

theorem narrower_iff (u cs a x) : ByPosition.verify u a = some x ↔
    audit u cs a = some x ∧ ¬ Gap u (a.entries.zip x.reports) ∧
      Many.Distinct (references a x.base) := by
  rw [Copies.changed,← Copies.audit_iff,old_iff u cs,and_assoc]

theorem added_iff {u cs a x} (ok : audit u cs a = some x) :
    Copies.audit u a = none ↔ Gap u (a.entries.zip x.reports) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have old := (old_iff ..).mpr ⟨ok,no⟩
    rw [h] at old
    contradiction
  · intro gap
    cases h : Copies.audit u a with
    | none => rfl
    | some y =>
      obtain ⟨n,d⟩ := (old_iff u cs a y).mp h
      cases Option.some.inj (ok.symm.trans n)
      exact (d gap).elim



theorem necessary {u cs a x} (ok : audit u cs a = some x) {pre r tail}
    (place : a.entries.zip x.reports = pre ++ r :: tail) {k p t}
    (back : r.2.delivered = some k) (mem : p ∈ tail) (named : p.2.mentioned = some k)
    (atTime : r.2.atReply = some t) (late : precedes u p.1.paid.time t = false) :
    Cited u cs a.file p k t ∧ p.2.duty.additional.isSome = true ∧ p.2.duty.need.signed = true ∧
      ∃ q, p.1.papers.request = some q ∧ q.whenAt.earlier p.1.paid.time = true ∧
        precedes u q.whenAt t = true := by
  have h := (audit_iff ..).mp ok
  obtain ⟨s,eq,cond⟩ := (h.2.2.1 pre r tail place k (.inl back) p mem).1 named
  cases Option.some.inj (eq.symm.trans atTime)
  rw [late] at cond
  have c := cond.resolve_left (by decide)
  have mp : p ∈ a.entries.zip x.reports := by
    rw [place]; exact List.mem_append_of_mem_right _ (.tail _ mem)
  obtain ⟨extra,sg,q,_,req,_,_,_,_,_,_,_,_,_,before⟩ := authority h mp c
  refine ⟨c,extra,sg,q,req,?_,before⟩
  cases u <;> simp only [precedes,← Bool.not_eq_true,Moment.through_iff,Moment.before_iff]
    at late before ⊢ <;> omega



theorem inspect_old_iff (u cs v a z) : Copies.inspect u v a = some z ↔
    ∃ x, audit u cs a = some x ∧ ¬ Gap u (a.entries.zip x.reports) ∧ summary v a x = z := by
  change (Copies.audit u a).map (summary v a) = some z ↔ _
  simp only [Option.map_eq_some',old_iff u cs,and_assoc]

theorem difference_iff (u cs v a) : inspect u cs v a ≠ Copies.inspect u v a ↔
    ∃ x, audit u cs a = some x ∧ Gap u (a.entries.zip x.reports) := by
  change (audit u cs a).map (summary v a) ≠ (Copies.audit u a).map (summary v a) ↔ _
  cases old : Copies.audit u a with
  | some x =>
    obtain ⟨now,no⟩ := (old_iff u cs a x).mp old
    simp [now,no]
  | none =>
    cases now : audit u cs a with
    | none => simp
    | some x => simp [(added_iff now).mp old]

theorem preserve {u v a z} (ok : Copies.inspect u v a = some z) (cs : Citations) :
    inspect u cs v a = some z := by
  obtain ⟨x,h,_,rfl⟩ := (inspect_old_iff u cs v a z).mp ok
  rw [inspect,h]
  rfl

theorem byPosition_iff (u cs v a s) : ByPosition.read u v a = some s ↔
    ∃ x, audit u cs a = some x ∧ ¬ Gap u (a.entries.zip x.reports) ∧
      Many.Distinct (references a x.base) ∧ body v a x = s := by
  simp only [ByPosition.read,Option.map_eq_some',narrower_iff u cs,and_assoc]

theorem inspect_empty (u v a) : inspect u [] v a = Copies.inspect u v a := by
  rw [inspect,empty]
  rfl



theorem after_citation {u cs a x} (ok : audit u cs a = some x) {pre r tail}
    (place : a.entries.zip x.reports = pre ++ r :: tail) {k p t}
    (back : r.2.delivered = some k) (mem : p ∈ tail) (named : p.2.mentioned = some k)
    (atTime : r.2.atReply = some t) (late : precedes u p.1.paid.time t = false) (v : When) :
    let n := remainingNeed v a x p.1 p.2
    n.original = false ∧ n.lossMark = false ∧
      (n.signed = true ↔ p.2.seen.signed = false ∧ ¬ Certified a x.base p.1) := by
  have mp : p ∈ a.entries.zip x.reports := by
    rw [place]; exact List.mem_append_of_mem_right _ (.tail _ mem)
  have mr : r ∈ a.entries.zip x.reports := by
    rw [place]; exact List.mem_append_of_mem_right _ (.head _)
  have sent : Delivered x p.2 := ⟨k,named,r.2,Ordered.right mr,back⟩
  obtain ⟨c,_,sg,_⟩ := necessary ok place back mem named atTime late
  have dutyAt := duty ((audit_iff ..).mp ok) mp v
  have can : (Series.context a.file p.1 p.2).canReturn = true := c.2.1
  refine ⟨?_,?_,?_⟩
  · exact Bool.eq_false_iff.mpr fun g => (dutyAt.2.1.mp g).2.2.2 sent
  · apply Bool.eq_false_iff.mpr
    intro g
    rcases (dutyAt.2.2.mp g).1 with z|z
    · exact Bool.noConfusion (can.symm.trans z.2.1)
    · exact Bool.noConfusion (can.symm.trans z.2.2.2)
  · have req := (row ((audit_iff ..).mp ok).2.1 mp).2
    obtain ⟨_,w⟩ := req
    have ask : Asked (Series.context a.file p.1 p.2) ∨
        Mark (Series.context a.file p.1 p.2) a.file.mode := w.2.1.2.2.2.1.mp sg
    rw [dutyAt.1]
    exact and_iff_right (by rcases ask with b|b; exact .inl b; exact .inr (.inl b))




def onlyPaper (d : DebtPaper) (cs : Citations) (a : Ledger) :=
  (a.entries.all fun e => e.papers.original.all (· == d) &&
    ((visible a.file.cut e).bind statedNumber).all (· == d.number)) &&
  cs.all fun z => z.2 == d.number && a.entries.any fun e =>
    e.paid.uid == z.1 && e.papers.original == some d && e.papers.request.isSome

def OnlyPaper (d : DebtPaper) (cs : Citations) (a : Ledger) :=
  (∀ e ∈ a.entries, (∀ j, e.papers.original = some j → j = d) ∧
    ∀ k, (visible a.file.cut e).bind statedNumber = some k → k = d.number) ∧
  ∀ z ∈ cs, z.2 = d.number ∧ ∃ e ∈ a.entries, e.paid.uid = z.1 ∧
    e.papers.original = some d ∧ ∃ q, e.papers.request = some q

theorem onlyPaper_iff (d cs a) : onlyPaper d cs a = true ↔ OnlyPaper d cs a := by
  have all {α : Type} [BEq α] [LawfulBEq α] (p : Option α) (y : α) :
      p.all (· == y) = true ↔ ∀ x, p = some x → x = y := by
    cases p <;> simp [Option.all]
  have someQ (p : Option Address) : p.isSome = true ↔ ∃ q, p = some q := by
    cases p <;> simp
  simp only [onlyPaper,OnlyPaper,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    all,someQ,beq_iff_eq,and_assoc]

def inspectFor (d : DebtPaper) (u : Relation) (cs : Citations) (v : When) (a : Ledger) :=
  if onlyPaper d cs a then inspect u cs v a else none

theorem inspectFor_iff (d u cs v a z) : inspectFor d u cs v a = some z ↔
    OnlyPaper d cs a ∧ inspect u cs v a = some z := by
  rw [inspectFor,← onlyPaper_iff]
  cases onlyPaper d cs a <;> simp




theorem two_iff (u cs) {a : Ledger} {b e g r s k t}
    (es : a.entries = [e,g]) (issued : Origin a.file.part a.file.deal a.file.cut b)
    (first : ReadAt a.file [] e r) (second : ReadAt a.file [e.paid] g s)
    (last : a.file.mode.part = .last) (stable : ∀ y ∈ a.entries, Agrees a b y)
    (ids : Many.Distinct (sheetIDs a)) (returned : r.delivered = some k)
    (time : r.atReply = some t) (mention : s.mentioned = some k) :
    audit u cs a = some ⟨b,[r,s]⟩ ↔
      (precedes u g.paid.time t = true ∨ Cited u cs a.file (g,s) k t) ∧
      s.handed ≠ some k ∧ s.delivered ≠ some k ∧ s.claimed ≠ some k := by
  rw [audit_iff]
  constructor
  · intro h
    have order := h.2.2.1
    rw [es] at order
    obtain ⟨tested,rest⟩ :=
      order [] (e,r) [(g,s)] rfl k (.inl returned) (g,s) (.head _)
    obtain ⟨j,whenAt,w⟩ := tested mention
    cases Option.some.inj (time.symm.trans whenAt)
    exact ⟨w,rest⟩
  · rintro ⟨window,rest⟩
    refine ⟨issued,?_,?_,last,stable,ids⟩
    · rw [es]
      exact .cons first (.cons second (.nil _))
    · rw [es]
      refine (pairs_cons u cs a.file (e,r) [(g,s)]).mpr ⟨?_,?_⟩
      · intro i back p mem
        have same : k = i := Option.some.inj (returned.symm.trans
          (back.elim id (handDelivered _ _ _ _ _ ((one_iff ..).mpr first))))
        subst i
        have eq : p = (g,s) := by simpa using mem
        subst p
        exact ⟨fun _ => ⟨t,time,window⟩,rest⟩
      · refine (pairs_cons u cs a.file (g,s) []).mpr ⟨?_,?_⟩
        · intro _ _ _ mem; cases mem
        · rintro (_|_) _ _ h <;> cases h

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.EarlyReceiptReference
