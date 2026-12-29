import EqATime

set_option autoImplicit false
namespace Compare.A
open Life
open Life.Transfer (Mark Pact Dispatch Decline Evidence)
open Obligations.DebtAssumption
open Obligations.Surety (Moment)

abbrev OldAgreement := Agreement Nat Nat
abbrev OldFacts := Facts Nat Nat
abbrev OldFile := File Nat Nat Nat
abbrev Entry := Obligations.ClaimTransfer.Entry Nat (Posting Nat Nat Nat)

structure Dossier where
  a : OldAgreement
  f : OldFacts

def Dossier.run (x : Dossier) (cut : Moment) :=
  x.a.decide x.f cut x.f.completeThrough

def reference (t : Terms) (id : Nat) : Ref Nat Nat :=
  ⟨t.debt,t.debt,id,id,t.creditor,t.original,t.incoming⟩

def agreement (t : Terms) (id : Nat) (who : Signers) (cl : Clause) : OldAgreement :=
  ⟨reference t id,who,⟨t.business,t.business,t.business⟩,cl,none⟩

def empty (t : Terms) (cut : Moment) : Dossier :=
  ⟨agreement t 0 .debtors .ordinary,{completeThrough := cut}⟩

def clause (sub offer : Bool) : Clause :=
  if sub then .subsidiary else if offer then .release else .ordinary

def refusal (a : OldAgreement) (when : Moment) : Message Nat Nat :=
  ⟨a.ref,.declineRelease,a.ref.original,a.ref.creditor,when,.received when,when⟩

def special (t : Terms) (id : Nat) (cl : Clause) (s through : Moment)
    (declined : Option Moment) : Dossier :=
  let a := agreement t id .creditorAndIncoming cl
  ⟨a,{completeThrough := through, assents := a.simultaneous s,
      messages := (declined.map (refusal a)).toList}⟩

def mandate (a : OldAgreement) (c : Mark) : Advance Nat Nat :=
  ⟨c.id,a.ref.contract,a.ref.debt,a.ref.creditor,a.ref.original,none,stamp c,none,true⟩

def delivered (a : OldAgreement) (w : Moment × Moment) : Message Nat Nat :=
  ⟨a.ref,.completedTransfer,a.ref.incoming,a.ref.creditor,w.1,.received w.2,w.2⟩



def ordinary (t : Terms) (id : Nat) (s through : Moment)
    (c : Option Mark) (notice : Option (Moment × Moment)) : Dossier :=
  let a := agreement t id .debtors .ordinary
  ⟨a,{completeThrough := through, assents := a.simultaneous s,
      advance := (c.map (mandate a)).toList,
      messages := (notice.map (delivered a)).toList}⟩


def letter (t : Terms) (e : Evidence) : Option (Moment × Moment) := do
  let d ← (e.sentTo t.creditor).head?
  let r ← (e.receipts.filter (fun m => m.dispatch == d.src.id)).head?
  return (stamp d.src,stamp r.src)

def objection (e : Evidence) : Option Moment := do
  let d ← e.declines.head?
  if d.effective then some (stamp d.src) else none



def encode (t : Terms) (e : Evidence) (through : Moment) : Dossier :=
  match e.pacts.head? with
  | none => empty t through
  | some a =>
    match a.route with
    | .creditorAndIncoming =>
      special t a.src.id (clause a.subsidiary a.offered) (stamp a.src) through (objection e)
    | .originalAndIncoming =>
      ordinary t a.src.id (stamp a.src) through e.consents.head? (letter t e)

def events (h : History) : Evidence := Transfer.collect (visible h)

def encodeOld (h : History) (through : Moment) := encode h.terms (events h) through

def runOld (h : History) (cut : Moment) := (encodeOld h cut).run cut

def source (t : Terms) (o through : Moment) (unitId : Nat)
    (ex : Obligations.ClaimTransfer.ExerciseTerms) : Source Nat Nat Nat :=
  { contract := t.debt, claim := ⟨t.debt,t.original,t.creditor,unitId,t.principal,true,.ordinary⟩,
    exercise := ex, time := o, through := through }

def file (t : Terms) (x : Dossier) (o : Moment) (unitId : Nat)
    (ex : Obligations.ClaimTransfer.ExerciseTerms) (rows : List Entry := []) : OldFile :=
  { debt := source t o x.f.completeThrough unitId ex,
    agreement := x.a, facts := x.f, journal := rows }

theorem source_fields (t : Terms) (o q : Moment) (u : Nat) (ex : Obligations.ClaimTransfer.ExerciseTerms) :
    let s := source t o q u ex
    s.claim.id = t.debt ∧ s.claim.quantity = t.principal ∧ s.claim.item = u ∧
    s.claim.monetary = true ∧ s.claim.debtor = t.original ∧ s.claim.creditor = t.creditor ∧
    s.time = o ∧ s.through = q ∧ s.includeOpening = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ref_fields (t : Terms) (e : Evidence) (q : Moment) :
    let r := (encode t e q).a.ref
    r.contract = t.debt ∧ r.debt = t.debt ∧ r.creditor = t.creditor ∧
    r.original = t.original ∧ r.incoming = t.incoming ∧ (encode t e q).f.completeThrough = q := by
  unfold encode
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem agreement_fields (t : Terms) (e : Evidence) (q : Moment) (a : Pact)
    (pact : e.pacts.head? = some a) :
    let x := encode t e q
    x.a.ref.agreement = a.src.id ∧ x.a.ref.version = a.src.id ∧
    x.f.assents = x.a.simultaneous (stamp a.src) ∧
    x.a.participants = [(a.parties t).first,(a.parties t).incoming] ∧
    x.a.signers = (match a.route with
      | .creditorAndIncoming => .creditorAndIncoming | .originalAndIncoming => .debtors) := by
  unfold encode
  rw [pact]
  cases ra : a.route <;> simp [Transfer.Pact.parties,ra] <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem before_self (m : Moment) : m.before m = false := by simp [Moment.before]


local macro "debtUnfold" "[" ns:ident,* "]" : tactic => do
  let ids := ns.getElems.map (fun n => Lean.mkIdent
    ((Lean.Name.mkNum `_private.Obligations.DebtAssumption 0) ++
     `Obligations.DebtAssumption ++ n.getId))
  `(tactic| simp only [$[$ids:ident],*])

local macro "perfUnfold" n:ident : tactic => do
  let i := Lean.mkIdent ((Lean.Name.mkNum `_private.Obligations.AssumedPerformance 0) ++
    `Obligations.DebtAssumption ++ n.getId)
  `(tactic| simp only [$i:ident])

theorem unsigned (x : Dossier) (q : Moment) (oc : x.a.ref.original ≠ x.a.ref.creditor)
    (oi : x.a.ref.original ≠ x.a.ref.incoming) (ci : x.a.ref.creditor ≠ x.a.ref.incoming)
    (known : x.f.completeThrough.before q = false) (h : x.a.signed x.f q = none) :
    x.run q = .ok {finding := .notAgreed} := by
  unfold Dossier.run Agreement.decide
  debtUnfold [Agreement.review]
  simp [known,before_self,
    oc,oi,ci,h,bind,Except.bind,pure,Except.pure]

theorem none_decision (t : Terms) (d : Timeline.Distinct t) (q through : Moment)
    (known : through.before q = false) :
    (empty t through).run q = .ok {finding := .notAgreed} := by
  exact unsigned _ _ (Ne.symm d.1) d.2.2.2.1 d.2.1 known (by rfl)

theorem pending (x : Dossier) (q s : Moment) (oc : x.a.ref.original ≠ x.a.ref.creditor)
    (oi : x.a.ref.original ≠ x.a.ref.incoming) (ci : x.a.ref.creditor ≠ x.a.ref.incoming)
    (known : x.f.completeThrough.before q = false) (signs : x.f.assents = x.a.simultaneous s)
    (early : q.before s = true) :
    x.run q = .ok {finding := .notAgreed} :=
  unsigned x q oc oi ci known (by rw [x.a.signed_simultaneous _ _ _ signs oc oi ci,early]; rfl)

def specialDecision (b : Bool) (cl : Clause) (s : Moment) (v : Bool) : Decision :=
  if !b then ⟨.notBusiness,.originalOnly,some s,none,false⟩ else
  match cl with
  | .release => ⟨.transferred,if v then .solidary else .replacement,some s,some s,v⟩
  | .subsidiary => ⟨.transferred,.subsidiary,some s,some s,false⟩
  | _ => ⟨.transferred,.solidary,some s,some s,false⟩

set_option maxHeartbeats 900000 in
theorem special_decision (t : Terms) (d : Timeline.Distinct t) (id : Nat) (cl : Clause)
    (real : cl ≠ .assumptionOrSurety) (s q through : Moment) (v : Option Moment)
    (known : through.before q = false) (active : q.before s = false)
    (legal : ∀ u, v = some u → u.before s = false ∧ q.before u = false) :
    (special t id cl s through v).run q = .ok (specialDecision t.business cl s v.isSome) := by
  let x := special t id cl s through v
  have sn : x.a.signed x.f q = some s := by
    rw [x.a.signed_simultaneous x.f s q rfl (Ne.symm d.1) d.2.2.2.1 d.2.1,active]
    rfl
  have oc := Ne.symm d.1
  have oi := d.2.2.2.1
  have ci := d.2.1
  change x.run q = _
  unfold Dossier.run Agreement.decide
  debtUnfold [Agreement.review, Agreement.arrangement, Agreement.withStart, Agreement.finish]
  simp only [sn]
  cases cl <;> try contradiction
  all_goals
    cases b : t.business <;>
      simp [x,special,agreement,reference,known,active,before_self,oc,oi,ci,b,
        specialDecision,Option.elim,pure,Except.pure,bind,Except.bind]
  cases v with
  | none =>
    debtUnfold [Agreement.arrivals,Arrivals.first,earliest]
    simp [pure,Except.pure,bind,Except.bind,List.forIn,List.forIn.loop]
  | some u =>
    obtain ⟨later,seen⟩ := legal u rfl
    have vu : through.before u = false := by simp [Moment.before] at known seen ⊢; omega
    debtUnfold [Agreement.arrivals,Arrivals.first,Arrivals.add,earliest]
    simp [refusal,later,seen,vu,before_self,pure,Except.pure,bind,Except.bind,List.forIn,List.forIn.loop]

def ordinaryDecision (s : Moment) (c : Option Mark) (w : Option (Moment × Moment)) : Decision :=
  match c with
  | none => ⟨.noConsent,.originalOnly,some s,none,false⟩
  | some _ => match w with
    | none => ⟨.awaitingNotice,.originalOnly,some s,none,false⟩
    | some z => ⟨.transferred,.replacement,some s,some z.2,false⟩

theorem ordinary_decision (t : Terms) (d : Timeline.Distinct t) (id : Nat)
    (s q through : Moment) (c : Option Mark) (w : Option (Moment × Moment))
    (known : through.before q = false) (active : q.before s = false)
    (prior : ∀ u, c = some u → (stamp u).before s = true)
    (seq : ∀ z, w = some z → z.1.before s = false ∧ z.2.before z.1 = false ∧ q.before z.2 = false) :
    (ordinary t id s through c w).run q = .ok (ordinaryDecision s c w) := by
  let x := ordinary t id s through c w
  have sn : x.a.signed x.f q = some s := by
    rw [x.a.signed_simultaneous x.f s q rfl (Ne.symm d.1) d.2.2.2.1 d.2.1,active]
    rfl
  have oc := Ne.symm d.1
  have oi := d.2.2.2.1
  have ci := d.2.1
  change x.run q = _
  unfold Dossier.run Agreement.decide
  debtUnfold [Agreement.review,Agreement.arrangement,Agreement.withStart]
  simp only [sn]
  simp [x,ordinary,agreement,reference,known,active,before_self,oc,oi,ci,
    pure,Except.pure,bind,Except.bind]
  cases c with
  | none =>
    cases w <;>
      debtUnfold [Agreement.arrivals,Arrivals.first,earliest] <;>
      simp [delivered,ordinaryDecision,List.forIn,List.forIn.loop,pure,Except.pure,bind,Except.bind]
  | some m =>
    have granted := prior m rfl
    debtUnfold [Advance.live,Agreement.arrivals,Arrivals.first,earliest]
    cases w with
    | none =>
      simp [mandate,ordinaryDecision,granted,List.forIn,List.forIn.loop,Option.any,pure,Except.pure,
        bind,Except.bind]
    | some z =>
      obtain ⟨sent,arrived,knownR⟩ := seq z rfl
      have vis : q.before z.1 = false := by simp [Moment.before] at knownR arrived ⊢; omega
      have seen : through.before z.1 = false := by simp [Moment.before] at known vis ⊢; omega
      have pr : through.before z.2 = false := by simp [Moment.before] at known knownR ⊢; omega
      debtUnfold [Arrivals.add,Agreement.finish]
      simp [mandate,delivered,ordinaryDecision,granted,List.forIn,List.forIn.loop,Option.any,
        sent,arrived,knownR,vis,seen,pr,before_self,pure,Except.pure,bind,Except.bind,Option.elim]




theorem refusal_late (t : Terms) (d : Timeline.Distinct t) (id : Nat) (cl : Clause)
    (real : cl ≠ .assumptionOrSurety) (s q through u : Moment)
    (known : through.before q = false) (active : q.before s = false)
    (after : u.before s = false) (future : q.before u = true) :
    (special t id cl s through (some u)).run q = .ok (specialDecision t.business cl s false) := by
  let x := special t id cl s through (some u)
  have sn : x.a.signed x.f q = some s := by
    rw [x.a.signed_simultaneous x.f s q rfl (Ne.symm d.1) d.2.2.2.1 d.2.1,active]
    rfl
  have oc := Ne.symm d.1
  have oi := d.2.2.2.1
  have ci := d.2.1
  change x.run q = _
  unfold Dossier.run Agreement.decide
  debtUnfold [Agreement.review, Agreement.arrangement, Agreement.withStart, Agreement.finish]
  simp only [sn]
  cases cl <;> try contradiction
  all_goals
    cases b : t.business <;>
      simp [x,special,agreement,reference,known,active,before_self,oc,oi,ci,b,
        specialDecision,Option.elim,pure,Except.pure,bind,Except.bind]
  debtUnfold [Agreement.arrivals,Arrivals.first,Arrivals.add,earliest]
  simp [refusal,after,future,pure,Except.pure,bind,Except.bind,List.forIn,List.forIn.loop]

theorem receipt_late (t : Terms) (d : Timeline.Distinct t) (id : Nat)
    (s q through : Moment) (c : Option Mark) (z : Moment × Moment)
    (known : through.before q = false) (active : q.before s = false)
    (prior : ∀ u, c = some u → (stamp u).before s = true)
    (sent : z.1.before s = false) (arrived : z.2.before z.1 = false)
    (proved : through.before z.2 = false) (future : q.before z.2 = true) :
    (ordinary t id s through c (some z)).run q = .ok (ordinaryDecision s c none) := by
  let x := ordinary t id s through c (some z)
  have sn : x.a.signed x.f q = some s := by
    rw [x.a.signed_simultaneous x.f s q rfl (Ne.symm d.1) d.2.2.2.1 d.2.1,active]
    rfl
  have oc := Ne.symm d.1
  have oi := d.2.2.2.1
  have ci := d.2.1
  change x.run q = _
  unfold Dossier.run Agreement.decide
  debtUnfold [Agreement.review,Agreement.arrangement,Agreement.withStart]
  simp only [sn]
  simp [x,ordinary,agreement,reference,known,active,before_self,oc,oi,ci,
    pure,Except.pure,bind,Except.bind]
  debtUnfold [Agreement.arrivals,Arrivals.first,earliest]
  cases c with
  | none => simp [delivered,ordinaryDecision,List.forIn,List.forIn.loop,pure,Except.pure,bind,Except.bind]
  | some m =>
    have granted := prior m rfl
    have seen : through.before z.1 = false := by simp [Moment.before] at proved arrived ⊢; omega
    debtUnfold [Advance.live,Arrivals.add]
    cases vis : q.before z.1 <;>
      simp [mandate,delivered,ordinaryDecision,granted,List.forIn,List.forIn.loop,Option.any,
        sent,arrived,proved,vis,seen,future,before_self,pure,Except.pure,bind,Except.bind]


theorem file_decision (f : OldFile) (q asOf : Moment)
    (s : Running Nat Nat f.debt.claim.quantity) (d : Decision)
    (accepted : f.atTime q asOf = .ok (s,d)) :
    f.agreement.decide f.facts q asOf = .ok d := by
  have unpack {α β : Type} {x : Except Problem α} {k : α → Except Problem β} {v : β} :
      (x >>= k) = .ok v ↔ ∃ z, x = .ok z ∧ k z = .ok v := by
    cases x <;> simp [bind,Except.bind]
  obtain ⟨_,_,h⟩ := unpack.mp accepted
  simp only [Source.run,pure_bind] at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  obtain ⟨a,ha,tail⟩ := unpack.mp h
  obtain ⟨_,_,tail⟩ := unpack.mp tail
  obtain ⟨_,_,p⟩ := unpack.mp tail
  cases p
  exact ha


theorem file_empty (t : Terms) (e : Evidence) (o q : Moment) (u : Nat)
    (ex : Obligations.ClaimTransfer.ExerciseTerms) (d : Decision)
    (ordering : q.before o = false)
    (start : (encode t e q).run o = .ok {finding := .notAgreed})
    (finish : (encode t e q).run q = .ok d) :
    ((file t (encode t e q) o u ex).atTime q q).map Prod.snd = .ok d := by
  obtain ⟨con,deb,k,old,_,complete⟩ := ref_fields t e q
  unfold Dossier.run at start finish
  rw [complete] at start finish
  unfold File.atTime
  perfUnfold File.check
  simp [file,source,con,deb,k,old,complete,ordering,before_self,start,
    Source.run,finish,Obligations.ClaimTransfer.rowsThrough,Option.any,
    pure,Except.pure,bind,Except.bind,List.forIn,List.forIn.loop,Except.mapError]
  <;> rfl

end Compare.A
