import MixBPrefix
import EqIMixed



set_option autoImplicit false
namespace Mixed.B
open Life Life.Model Compare
open Obligations.DebtAssumption
open Obligations.Surety (Moment)

variable {i : Input} {a : Answer} {xs ys : List Event} {e : Event}



structure Common (i : Input) : Prop where
  valid : A.validInput i = true
  reading : A.Consistent i.rules
  earlier : ∀ xs e ys, visible i.raw = xs ++ e :: ys →
    Compare.B.effect i.raw.terms e ≠ .idle →
    (A.events ⟨i.raw.terms,e.day,xs⟩).error? i.raw.terms = none

theorem old_role (h : Common i) (seq : visible i.raw = xs ++ e :: ys)
    (outside : Compare.B.effect i.raw.terms e ≠ .idle) :
    ∃ d, Compare.B.ruling i.raw.terms (I.basis i) (A.atEvent e) = .ok d ∧
      ∀ w, (debt ⟨i.raw.terms,e.day,xs⟩ i.rules).debtor w = some true →
        Compare.B.owes i.raw.terms d w = true := by
  have monetary : I.Monetary e := by
    cases he : e.fact <;> simp [Compare.B.effect,he] at outside
    · exact .inl ⟨_,_,_,_,he⟩
    · exact .inr ⟨_,_,he⟩
  have core := (A.valid_iff _).mp h.valid
  let g := Timeline.project i.raw
  have can : Timeline.Canonical g := Timeline.prepared (A.prepared_input core)
  have row : g.events = xs ++ e :: ys := seq
  have priorEq := (C.prior_exact can.valid row).1
  have inv : A.events g = A.events i.raw := I.projectEvents i
  have full : (A.events g).error? g.terms = none := by rw [inv];exact core.2.2.2.1
  have rep : A.Represented i.rules (A.events g) := by rw [inv];exact core.2.2.2.2
  obtain ⟨d,decision,roles⟩ := A.debtor_at_row can full rep h.reading row monetary
    (by rw [priorEq];exact h.earlier _ _ _ seq outside)
  have clock : A.close g = A.close i.raw := by
    unfold A.close;dsimp only [g];rw [A.visible_twice];rfl
  unfold A.encodeOld at decision
  rw [clock,inv] at decision
  refine ⟨d,?_,?_⟩
  · rw [I.decision,A.Dossier.run,(show (A.encodeOld i.raw (A.close i.raw)).f.completeThrough =
        A.close i.raw from (I.document i).2.2)]
    exact decision
  · rw [priorEq] at roles
    intro w yes
    have owing : A.owes i.raw.terms d w = some true := (roles w).trans yes
    unfold A.owes at owing
    unfold Compare.B.owes
    split at owing
    · simp [show (w == i.raw.terms.original) = true from by assumption,Option.some.inj owing]
    split at owing
    · simp [show (w == i.raw.terms.incoming) = true from by assumption,Option.some.inj owing]
    contradiction

theorem proper (all : Model.evaluate i = .ok a) (h : Common i) :
    ∀ e ∈ visible i.raw, Compare.B.Proper i.raw.terms (I.basis i) (I.shift e) := by
  intro e m
  obtain ⟨xs,ys,seq⟩ := A.split_mem m
  obtain ⟨b,v,f,_,_,_,history,tag,_,_,_⟩ := at_event all seq
  obtain ⟨valid,_⟩ := real_run all
  have names := (valid.atRow xs e ys seq).named
  unfold Compare.B.Proper
  rw [show Compare.B.effect i.raw.terms (I.shift e) = Compare.B.effect i.raw.terms e from rfl]
  unfold Compare.B.effect
  cases fact : e.fact <;> try exact True.intro
  case paid x y w n =>
    by_cases dest : y = i.raw.terms.creditor
    · subst y
      simp only [Posted,fact,ite_true] at tag
      obtain ⟨d,old,owes⟩ := old_role h seq (by simp [Compare.B.effect,fact])
      have role := tag.1.owes
      obtain ⟨k,payer⟩ := tag.1.party
      unfold Compare.B.Payer at payer
      rw [history] at role payer
      rw [fact] at names
      obtain ⟨_,_,nw,diff⟩ := names
      simp only [ite_true]
      refine ⟨diff,d,old,owes _ role,?_⟩
      split
      · next xP =>
        rw [xP]
        simp [Timeline.debtorRole] at nw
        rcases nw with rfl|rfl
        · exact Ne.symm valid.distinct.2.2.2.2.1
        · exact Ne.symm valid.distinct.2.2.2.2.2
      next xP =>
        simp only [if_neg xP] at payer
        exact owes _ payer.1
    · simp [dest]
  case offsetApplied w n =>
    simp only [Posted,fact] at tag
    obtain ⟨d,old,owes⟩ := old_role h seq (by simp [Compare.B.effect,fact])
    have role := tag.1.liable
    rw [history] at role
    exact ⟨d,old,owes _ role⟩

theorem old_prefixes (all : Model.evaluate i = .ok a) (h : Common i) :
    I.Prefixes i a := by
  intro xs ys seq
  obtain ⟨b,z⟩ := prefixes all _ _ seq
  obtain ⟨s,st,amt⟩ := I.prefixValue (i := i) (xs := xs)
    (fun e m => proper all h e (by rw [seq]; exact List.mem_append_of_mem_left _ m))
  have value := amt.trans (congrArg I.dated z.totals.external.symm)
  have remaining : s.account.remaining = b.remaining := congrArg Compare.B.Totals.left value
  exact ⟨s,b,st,z.actual,value,z.totals.trace,z.totals.sound.once,
    congrArg Compare.B.Totals.used value,by rw [remaining];exact z.stable.decreases,z.stable.rows⟩



theorem documents {d : Decision} (all : Model.evaluate i = .ok a)
    (r : I.Parties i a d) :
    Compare.B.FileData i.raw.terms (I.basis i) d ∧
    Compare.B.Window (I.basis i) ((visible i.raw).map I.shift) := by
  let g := Timeline.project i.raw
  have can : Timeline.Canonical g := by
    have z := Timeline.prepared ((graph _ _).mp all).prepared
    rw [(Compare.B.evaluated_totals all).1] at z
    exact z
  obtain ⟨x,rest,start,_,_⟩ := A.openings g can
  have list : visible i.raw = x :: rest := start
  have first : (I.basis i).first = A.atEvent x := by simp [I.basis,list]
  have date : (A.close i.raw).before (A.atEvent x) = false :=
    ((A.close_mem i.raw x).mp (by rw [list];exact .head ..)).2.2
  constructor
  · refine ⟨by rw [first];exact date,by rw [(I.document i).2.2];exact A.before_self _,?_,?_⟩
    · rw [first,I.decision]
      have yes := A.at_open can start date
      unfold A.encodeOld at yes
      rw [I.projectEvents] at yes
      exact ⟨_,yes,rfl⟩
    · rw [I.decision]; exact r.1
  · intro e m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    rw [first,(I.clocks y x).1]
    refine ⟨?_,((A.close_mem _ _).mp my).2.2⟩
    rw [list] at my
    rcases List.mem_cons.mp my with rfl|m
    · exact A.before_self _
    obtain ⟨u,v,row⟩ := A.split_mem m
    have ord := (can.valid.atRow (x::u) y v (by rw [start,row];rfl)).ordered x (.head ..)
    rw [← A.event_order] at ord
    simp [Moment.before] at ord ⊢
    omega

theorem old_file {d : Decision} {s : Compare.B.State i.raw.terms}
    (all : Model.evaluate i = .ok a) (r : I.Parties i a d) (st : I.oldStream i = .ok s)
    (no : Compare.B.NoOffset i.raw.terms (visible i.raw)) :
    (I.oldFile i).atTime (A.close i.raw) (A.close i.raw) = .ok (s,d) := by
  obtain ⟨pack,window⟩ := documents all r
  have no' : Compare.B.NoOffset i.raw.terms ((visible i.raw).map I.shift) := by
    intro e m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    exact no y my
  unfold I.oldFile
  change (Compare.B.dossier _ _ _).atTime (I.basis i).cut (I.basis i).cut = _
  rw [Compare.B.file_run pack (I.shiftValid (real_run all).1) window no']
  unfold I.oldStream I.oldPrefix at st
  rw [st];rfl



theorem external (all : Model.evaluate i = .ok a) (h : Common i) : I.External i a := by
  obtain ⟨d,r⟩ := I.sides all ((A.domain_iff _).mpr
    ⟨((A.valid_iff _).mp h.valid).2.2.2.2,A.consistent_all h.reading _ _⟩)
  obtain ⟨s,st,eq⟩ := I.prefixValue (proper all h)
  obtain ⟨_,_,trace,raw⟩ := Compare.B.evaluated_totals all
  have same := eq.trans (congrArg I.dated raw.symm)
  have left : s.account.remaining = a.book.remaining := congrArg Compare.B.Totals.left same
  obtain ⟨cd,_,cn,_⟩ := A.amounts r.2
  have z := (graph _ _).mp all
  exact ⟨d,s,r,st,same,(mixed all).1.terms,trace,by rw [left];exact cd,by rw [left];exact cn,
    old_file all r st,old_prefixes all h,I.readyAt z.cover (A.visible_all (Timeline.prepared z.prepared))⟩


theorem old_id (all : Model.evaluate i = .ok a) (h : Common i)
    (seq : visible i.raw = xs ++ e :: ys) :
    ∃ s u, I.oldPrefix i xs = .ok s ∧
      Compare.B.oldStep i.raw.terms (I.basis i) s (I.shift e) = .ok u ∧
      Ledger.occurrences e.id a.book.ids = 1 ∧
      a.book.cost e.id .credited = u.account.received - s.account.received ∧
      a.book.cost e.id .excess = u.excess - s.excess ∧
      u.account.remaining + a.book.cost e.id .credited = s.account.remaining ∧
      amountAt a.book (fun l => l.creditedBy .surety) e.id =
        u.thirdPartyApplied - s.thirdPartyApplied := by
  obtain ⟨b,v,f,l,st,_,_,_,post,id,delta⟩ := at_event all seq
  obtain ⟨s,run,raw⟩ := I.prefixValue (i := i) (xs := xs)
    (fun e m => proper all h e (by rw [seq];exact List.mem_append_of_mem_left _ m))
  obtain ⟨u,next,inc⟩ := Compare.B.old_step s (proper all h _
    (by rw [seq];exact List.mem_append_of_mem_right _ (.head ..)))
  have prev := raw.trans (congrArg I.dated l.totals.external.symm)
  rw [prev] at inc
  have curr : Compare.B.readOld u = I.dated (Compare.B.readZ v) := by
    rw [st.oldView]
    exact inc.trans (I.shiftFold i.raw.terms [e] (Compare.B.readZ b))
  have paid : s.account.received = b.credited := congrArg Compare.B.Totals.applied prev
  have paid' : u.account.received = v.credited := congrArg Compare.B.Totals.applied curr
  have over : s.excess = b.excess := congrArg Compare.B.Totals.excess prev
  have over' : u.excess = v.excess := congrArg Compare.B.Totals.excess curr
  have left : s.account.remaining = b.remaining := congrArg Compare.B.Totals.left prev
  have left' : u.account.remaining = v.remaining := congrArg Compare.B.Totals.left curr
  have use : s.thirdPartyApplied = b.creditedBy .surety := congrArg Compare.B.Totals.used prev
  have use' : u.thirdPartyApplied = v.creditedBy .surety := congrArg Compare.B.Totals.used curr
  refine ⟨s,u,run,next,id.occurs,?_,?_,?_,?_⟩
  · rw [paid,paid',id.paid,post];simp [Ledger.Book.post,Ledger.Book.credited,
      Ledger.total_append,Ledger.total,Nat.add_sub_cancel_left]
  · rw [over,over',id.extra,post];simp [Ledger.Book.post,Ledger.Book.excess,
      Ledger.total_append,Ledger.total,Nat.add_sub_cancel_left]
  · rw [left,left',id.paid,post,Nat.add_comm]; exact (Ledger.line_bounds _).1
  · rw [use,use'];unfold Ledger.Book.creditedBy;rw [delta,Nat.add_sub_cancel_left]

end Mixed.B
