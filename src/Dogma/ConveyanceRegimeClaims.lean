import Dogma.ConveyanceRegimePassage

set_option autoImplicit false
namespace Dogma.Cession.Regime

open Exchange





def Verified (x : File) (h : Facts) (t : Moment) (e : Evidence) :=
  h.review.about = (moved x t).m ∧ h.review.contract = x.contract ∧
    t.through h.review.known = true ∧ h.review.known.through h.seen = true ∧
    h.review.failure = e

theorem verified_iff (x h t e) (k : e ≠ .unknown) :
    answer (moved x t) h.review h.seen = e ↔ Verified x h t e := by
  simp only [answer,Bool.and_eq_true,beq_iff_eq,Verified,moved,and_assoc]
  split <;> simp_all [Ne.symm k]

def Acquired (x : File) (h : Facts) (t : Moment) (s : Share) :=
  Reached x h t ∧ Verified x h t .no ∧ Split x.right (moved x t).m x.right.b.units s

theorem acquired_iff {p h d} (a : evaluate p h = .ok d) (t s) :
    d.progress = .assessed t (.acquired s) ↔ Acquired d.agreement h t s := by
  obtain ⟨_,ok,_,_,b⟩ := (evaluate_iff ..).mp a
  rw [b,assessed_iff ok]
  simp only [Acquired,← verified_iff _ _ _ _ (by decide : Evidence.no ≠ .unknown),
    ← split_iff]
  apply and_congr_right
  intro _
  unfold effects
  cases answer (moved d.agreement t) h.review h.seen <;>
    cases (moved d.agreement t).offer <;> simp
  all_goals rfl

theorem actualChange {p h d t s} (a : evaluate p h = .ok d)
    (b : d.progress = .assessed t (.acquired s)) :
    change d.agreement.right (proposal (moved d.agreement t)) h.cut true = some s ∧
    s.acquired.b = replace d.agreement.right.b .creditor d.agreement.m.next ∧
    s.prior.b.units = 0 ∧ s.atDate = t := by
  obtain ⟨g,_,w⟩ := (acquired_iff a t s).mp b
  have v := laterFormed ((evaluate_iff ..).mp a).2.1 g.2.1
  rw [← split_iff] at w
  subst s
  exact ⟨proposal_full _ _ v,rfl,Nat.sub_self _,rfl⟩

theorem invalid_iff {p h d} (a : evaluate p h = .ok d) (t r) :
    d.progress = .assessed t (.invalid r) ↔
      Reached d.agreement h t ∧ Verified d.agreement h t .yes ∧
      request (moved d.agreement t) h.review h.reading h.cut h.seen h.prices h.costs = r := by
  obtain ⟨_,ok,_,_,b⟩ := (evaluate_iff ..).mp a
  rw [b,assessed_iff ok,← verified_iff _ _ _ _ (by decide : Evidence.yes ≠ .unknown)]
  have c : cash (moved d.agreement t) = true := ((proper_iff ..).mp ok).1
  cases s : answer (moved d.agreement t) h.review h.seen <;>
    cases o : (moved d.agreement t).offer <;> simp [effects,cash,s,o] at c ⊢

def Decision.originalClaim (d : Decision) : Option Bond :=
  match d.progress with
  | .assessed _ (.acquired s) => some s.acquired.b
  | _ => none

def collect (z : Price) : Option Bond :=
  if 0 < z.matured then some {z.obligation.bond with units := z.matured} else none




def Decision.dueByTerms (d : Decision) := d.account.bind collect


def Decision.priceClaim (d : Decision) : Option Bond :=
  match d.progress with
  | .assessed _ (.acquired _) => d.account.bind collect
  | _ => none



def Decision.recourse (d : Decision) : Option (Person × Person × Return.Result) :=
  match d.progress with
  | .assessed _ (.invalid r) => some (d.agreement.m.next,d.agreement.m.old,r)
  | _ => none

theorem original_iff {p h d} (a : evaluate p h = .ok d) (b) :
    d.originalClaim = some b ↔
      (∃ t s, Acquired d.agreement h t s) ∧
      b = replace d.agreement.right.b .creditor d.agreement.m.next := by
  constructor
  · unfold Decision.originalClaim
    split
    · rename_i t s k
      intro e
      exact ⟨⟨t,s,(acquired_iff a ..).mp k⟩,(Option.some.inj e).symm.trans
        (actualChange a k).2.1⟩
    · intro e; contradiction
  · rintro ⟨⟨t,s,g⟩,rfl⟩
    have k := (acquired_iff a ..).mpr g
    simp [Decision.originalClaim,k,(actualChange a k).2.1]

def PriceFacts (x : File) (h : Facts) (b : Bond) :=
  ∃ k n u v, x.offer = .sale k n u ∧ u.through h.cut = true ∧
    Received (obligation x (.money k) n u).bond h.cut h.prices v ∧ v < n ∧
    b = ⟨x.priceKey,x.contract,x.m.id,.agreement,x.m.next,x.m.old,.doAct,.money k,n-v⟩

theorem collect_iff {x h} (ok : Proper x h) (b) :
    (bill x h.cut h.prices).bind collect = some b ↔ PriceFacts x h b := by
  have c := ((proper_iff ..).mp ok).1
  cases e : x.offer with
  | gift => simp [bill,term,e,PriceFacts]
  | barter => simp [cash,e] at c
  | sale k n u =>
    have pos (i j : Nat) : 0 < i-j ↔ j < i := by omega
    cases w : u.through h.cut <;>
      simp [bill,term,e,PriceFacts,collect,statement,obligation,← received_iff,
        w,and_assoc,pos]
    exact fun _ => eq_comm

theorem dueByTerms_iff {p h d} (a : evaluate p h = .ok d) (b) :
    d.dueByTerms = some b ↔ PriceFacts d.agreement h b := by
  obtain ⟨_,ok,_,account,_⟩ := (evaluate_iff ..).mp a
  rw [Decision.dueByTerms,account,collect_iff ok]

theorem price_iff {p h d} (a : evaluate p h = .ok d) (b) :
    d.priceClaim = some b ↔
      (∃ t s, Acquired d.agreement h t s) ∧ PriceFacts d.agreement h b := by
  obtain ⟨_,ok,_,account,_⟩ := (evaluate_iff ..).mp a
  rw [← collect_iff ok,← account]
  constructor
  · unfold Decision.priceClaim
    split
    · rename_i t s k
      exact fun e => ⟨⟨t,s,(acquired_iff a ..).mp k⟩,e⟩
    · intro e; contradiction
  · rintro ⟨⟨t,s,g⟩,w⟩
    simp [Decision.priceClaim,(acquired_iff a ..).mpr g,w]

theorem defectBoundary (d : Decision) (t r)
    (b : d.progress = .assessed t (.invalid r)) :
    d.originalClaim = none ∧ d.priceClaim = none ∧
    d.recourse = some (d.agreement.m.next,d.agreement.m.old,r) := by
  simp [Decision.originalClaim,Decision.priceClaim,Decision.recourse,b]

def Contribution (x : File) (h : Facts) (n : Nat) :=
  (x.offer = .gift ∧ n = 0) ∨ ∃ k a u, x.offer = .sale k a u ∧
    Received (obligation x (.money k) a u).bond h.cut h.prices n

theorem paid_iff {x h} (a : Proper x h) (t n) :
    n = paid (moved x t) h.cut h.prices ↔ Contribution x h n := by
  have c := ((proper_iff ..).mp a).1
  rw [paid,(unchanged ..).2]
  cases e : x.offer <;>
    simp [cash,e,Contribution,bill,term,statement,← received_iff,and_assoc] at c ⊢
  all_goals exact eq_comm




def recognized (y : File) (h : Facts) :=
  h.costs.filter (Return.eligible y.m [.foundational h.review.ground] h.cut.day h.seen.day)

def Additional (y : File) (h : Facts) (n damage : Nat) :=
  let xs := recognized y h
  Many.Distinct (h.costs.map Return.Cost.id) ∧ Many.Distinct (xs.map Return.Cost.id) ∧
    (∀ c ∈ xs, y.m.date.day ≤ c.incurred ∧ c.incurred ≤ c.known ∧
      c.included ≤ c.expense - c.anyway) ∧
    Return.sum Return.Cost.included xs ≤ n ∧
    damage + Return.sum Return.Cost.included xs =
      Return.sum (fun c => c.expense - c.anyway) xs

private theorem dayLe {x y : Moment} (u : x.through y = true) : x.day ≤ y.day := by
  rw [Moment.through_iff] at u
  omega

private theorem recovery (y : File) (h : Facts) (n damage : Nat)
    (pos : 0 < y.right.b.units) (past : y.m.date.through h.cut = true)
    (seen : h.cut.through h.seen = true) (k : y.m.date.through h.review.known = true)
    (v : h.review.known.through h.seen = true) :
    request y h.review h.reading h.cut h.seen h.prices h.costs = .due n damage ↔
      h.reading = .list ∧ n = paid y h.cut h.prices ∧ Additional y h n damage := by
  let risk : Return.Risk := ⟨y.m,.foundational h.review.ground,[],true,true⟩
  have only (j : Nat) (after : y.m.date.day ≤ j) :
      Return.basis y.m risk j h.seen.day [found y h.review] = [.foundational h.review.ground] := by
    simp [Return.basis,Warranty.defects,Warranty.reaches,found,risk,Warranty.inTime,
      Warranty.matched,Warranty.shift,after,dayLe k,dayLe v]
  have choice : Return.entitled h.reading [.foundational h.review.ground] = true ↔
      h.reading = .list := by cases h.reading <;> simp [Return.entitled,Return.applies]
  have cause (c : Return.Cost) (mem : c ∈ recognized y h) (a : y.m.date.day ≤ c.incurred) :
      c.cause ∈ Return.basis y.m risk c.incurred h.seen.day [found y h.review] := by
    rw [only _ a]
    exact ((Return.qualified ..).mp mem).2.2.2.1
  change Return.claim y.m risk h.reading .entire (paid y h.cut h.prices)
    y.right.b.units y.right.b.units h.cut.day h.seen.day [found y h.review] h.costs =
    .due n damage ↔ _
  refine (Return.due_iff ..).trans ?_
  have g : risk.priceLoss = .foundational h.review.ground := rfl
  have b : risk.assignment = y.m := rfl
  have z : risk.known = true := rfl
  have present : Warranty.Concern.foundational h.review.ground ∈ [Warranty.Concern.foundational h.review.ground] := by simp
  simp only [only _ (dayLe past),g,b,z,present,dayLe past,dayLe seen,
    choice,Return.Value,pos,Nat.le_refl,true_and]
  constructor
  · rintro ⟨ids,view,_,cash,rest⟩
    exact ⟨view,cash,ids,rest⟩
  · rintro ⟨view,cash,ids,good,limits,rest⟩
    exact ⟨ids,view,fun c m => cause c m (limits c m).1,cash,good,limits,rest⟩

theorem recourse_iff {p h d} (a : evaluate p h = .ok d) (who against n damage) :
    d.recourse = some (who,against,.due n damage) ↔
      who = d.agreement.m.next ∧ against = d.agreement.m.old ∧
      ∃ t, Reached d.agreement h t ∧ Verified d.agreement h t .yes ∧
        h.reading = .list ∧ Contribution d.agreement h n ∧
        Additional (moved d.agreement t) h n damage := by
  have ok := ((evaluate_iff ..).mp a).2.1
  have f (t) : d.progress = .assessed t (.invalid (.due n damage)) ↔
      Reached d.agreement h t ∧ Verified d.agreement h t .yes ∧
        h.reading = .list ∧ Contribution d.agreement h n ∧
        Additional (moved d.agreement t) h n damage := by
    rw [invalid_iff a]
    apply and_congr_right
    intro r
    apply and_congr_right
    intro good
    rw [recovery (moved d.agreement t) h n damage ok.2.2.1.2.2.1 r.2.1 ok.2.2.2.2.2 good.2.2.1 good.2.2.2.1,
        paid_iff ok]
  simp only [← f]
  cases e : d.progress with
  | assessed t z => cases z <;> simp [Decision.recourse,e,and_assoc,eq_comm]
  | _ => simp [Decision.recourse,e]


def legacy : Except Stop Decision → Option Report
  | .ok d =>
      match d.progress with
      | .assessed t z =>
        if t = d.agreement.m.date then some ⟨d.agreement.offer,d.account,z⟩ else none
      | _ => none
  | .error _ => none

def Common (x : File) (h : Facts) :=
  cash x = true ∧ h.voidBasis = false ∧ (x.offer = .gift → h.giftBan = false) ∧
  Assent h x.m.date.day ∧ date x h = some x.m.date ∧
  Votes.Permitted x.right x.m x.right.b.units h.approvals

theorem compatibility (x h r) :
    legacy (evaluate (.ofFile x) h) = some r ↔
      decideFile x h.review h.reading h.cut h.seen h.prices h.costs = some r ∧ Common x h := by
  have cond :
      (decideFile x h.review h.reading h.cut h.seen h.prices h.costs = some r ∧ Common x h) ↔
      (Proper x h ∧ date x h = some x.m.date ∧
        Votes.features x.right x.m x.right.b.units h.approvals = true ∧
        r = ⟨x.offer,bill x h.cut h.prices,effects x h.review h.reading h.cut h.seen h.prices h.costs⟩) := by
    simp only [report_iff,Common,proper_iff,Votes.features_iff,Assent,Bargains.assent]
    constructor
    · rintro ⟨⟨v,s,e⟩,c,b,g,j,w,a⟩
      exact ⟨⟨c,b,g,j,v,s⟩,w,a,e⟩
    · rintro ⟨⟨c,b,g,j,v,s⟩,w,a,e⟩
      exact ⟨⟨v,s,e⟩,c,b,g,j,w,a⟩
  rw [cond]
  cases e : prepare (.ofFile x) h with
  | error why =>
    have no : ¬ Proper x h := fun a => by rw [(prepareFile_iff ..).mpr a] at e; contradiction
    simp [evaluate,e,no,legacy]
  | ok y =>
    have id : x = y := by
      have q := ((prepare_iff ..).mp e).1
      cases x; cases y; simp [Papers.ofFile] at q
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := q
      rfl
    subst y
    have ok := (prepareFile_iff ..).mp e
    have past := ok.2.2.1.1
    simp only [evaluate,e,legacy,ok,true_and]
    cases k : date x h with
    | none => simp [stage,k]
    | some t =>
      by_cases same : t = x.m.date
      · subst t
        have m : moved x x.m.date = x := rfl
        cases f : Votes.features x.right x.m x.right.b.units h.approvals <;>
          simp [stage,inspectDate,k,past,m,f]
        exact eq_comm
      · cases b : t.through h.cut <;>
          cases f : Votes.features (moved x t).right (moved x t).m (moved x t).right.b.units h.approvals <;>
            simp [stage,k,inspectDate,same,b,f]




theorem silentTransfer_iff {p h d} (a : evaluate p h = .ok d)
    (sil : d.timing = .silence) (s) :
    d.progress = .assessed d.agreement.m.date (.acquired s) ↔
      Votes.Permitted d.agreement.right d.agreement.m d.agreement.right.b.units h.approvals ∧
      Verified d.agreement h d.agreement.m.date .no ∧
      Split d.agreement.right d.agreement.m d.agreement.right.b.units s := by
  obtain ⟨_,ok,timing,_⟩ := (evaluate_iff ..).mp a
  obtain ⟨law,pact⟩ := (silence_iff h).mp (timing.symm.trans sil)
  rw [acquired_iff a]
  have same : moved d.agreement d.agreement.m.date = d.agreement := rfl
  simp only [Acquired,Reached,← date_iff ok,ordinary ok pact law,ok.2.2.1.1,same,true_and]




def motives (x : File) (h : Facts) (t : Moment) (extra : Evidence) :=
  Evidence.conclude (extra.options.filter (fun _ => date x h == some t)) id

theorem motive_iff (x h t extra b) :
    (motives x h t extra).allows b = true ↔ extra.allows b = true ∧ date x h = some t := by
  simp [motives,Evidence.conclude_iff,List.mem_filter,Evidence.option_iff]



def Arrived (start finish : Moment) (travel : Nat) := start.day + travel ≤ finish.day

theorem distance {p h d s t} (a : evaluate p h = .ok d) (sil : d.timing = .silence)
    (z : d.progress = .assessed t (.acquired s)) (travel : Nat) :
    s.atDate = d.agreement.m.date ∧
    (Arrived d.agreement.m.date s.atDate travel ↔ travel = 0) ∧
    motives d.agreement h s.atDate .unknown = .unknown := by
  obtain ⟨_,ok,timing,_⟩ := (evaluate_iff ..).mp a
  obtain ⟨law,pact⟩ := (silence_iff h).mp (timing.symm.trans sil)
  have k := ordinary ok pact law
  have actual := (date_iff ok _).mpr ((acquired_iff a ..).mp z).1.1
  have e := (actualChange a z).2.2.2.trans (Option.some.inj (actual.symm.trans k))
  rw [e]
  refine ⟨rfl,?_,?_⟩
  · unfold Arrived
    omega
  · simp only [motives,k,beq_self_eq_true]
    rfl


def Accounted (x : File) (h : Facts) : Option Price → Prop
  | none => x.offer = .gift
  | some q =>
    term x = some q.obligation ∧ Received q.obligation.bond h.cut h.prices q.paid ∧
    q.paid + q.left = q.obligation.bond.units ∧
    q.matured = (if q.obligation.due.through h.cut then q.left else 0)

theorem account_iff {x h} (a : Proper x h) (q) :
    bill x h.cut h.prices = q ↔ Accounted x h q := by
  cases q with
  | none => simp [Accounted,bill,gift_iff]
  | some q =>
    constructor
    · intro e
      exact (Exchange.balance _ _ _ _ ((proper_iff ..).mp a).2.2.2.2.1 e).2
    · cases q with
      | mk z paid left due =>
        simp only [Accounted]
        rintro ⟨termEq,receipt,sum,rfl⟩
        rw [← received_iff] at receipt
        simp only [bill,termEq,Option.map,statement,receipt]
        have diff : z.bond.units - paid = left := by omega
        rw [diff]



theorem history_iff (p h x forward reverse account t s) :
    (∃ d, evaluate p h = .ok d ∧ d.agreement = x ∧
      promised d.agreement = forward ∧ term d.agreement = reverse ∧
      d.account = account ∧ d.progress = .assessed t (.acquired s)) ↔
    p = .ofFile x ∧ Proper x h ∧ Mutual x forward reverse ∧
      Accounted x h account ∧ Acquired x h t s := by
  constructor
  · rintro ⟨d,e,rfl,f,r,rfl,g⟩
    obtain ⟨same,a,_,b,_⟩ := (evaluate_iff ..).mp e
    exact ⟨same,a,(mutual_iff a ..).mp ⟨f,r⟩,(account_iff a ..).mp b.symm,(acquired_iff e ..).mp g⟩
  · rintro ⟨rfl,a,terms,ledger,pass⟩
    let d : Decision := ⟨x,source h,bill x h.cut h.prices,stage x h⟩
    have e : evaluate (.ofFile x) h = .ok d := (evaluate_iff ..).mpr ⟨rfl,a,rfl,rfl,rfl⟩
    obtain ⟨f,r⟩ := (mutual_iff a ..).mpr terms
    exact ⟨d,e,rfl,f,r,(account_iff a ..).mpr ledger,(acquired_iff e ..).mpr pass⟩

theorem pending_iff {p h d} (a : evaluate p h = .ok d) (t) :
    d.progress = .assessed t .pending ↔
      Reached d.agreement h t ∧
        (h.review.about ≠ (moved d.agreement t).m ∨
          h.review.contract ≠ d.agreement.contract ∨
          t.through h.review.known = false ∨ h.review.known.through h.seen = false ∨
          h.review.failure = .unknown) := by
  obtain ⟨_,ok,_,_,b⟩ := (evaluate_iff ..).mp a
  rw [b,assessed_iff ok]
  apply and_congr_right
  intro _
  have test (x : File) :
      effects x h.review h.reading h.cut h.seen h.prices h.costs = .pending ↔
        answer x h.review h.seen = .unknown := by
    cases u : answer x h.review h.seen <;> cases o : x.offer <;> simp [effects,u,o]
  rw [test]
  simp only [answer,moved]
  split <;> simp_all [or_assoc]
  rename_i failure
  by_cases same : h.review.about = (moved d.agreement t).m
  · refine Or.inr ?_
    by_cases c : h.review.contract = d.agreement.contract
    · cases k : t.through h.review.known
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl (failure same c k)))
    · exact .inl c
  · exact .inl same

theorem conflict_iff {p h d} (a : evaluate p h = .ok d) (t) :
    d.progress = .assessed t .conflict ↔
      Reached d.agreement h t ∧ Verified d.agreement h t .conflict := by
  obtain ⟨_,ok,_,_,b⟩ := (evaluate_iff ..).mp a
  rw [b,assessed_iff ok,← verified_iff _ _ _ _ (by decide : Evidence.conflict ≠ .unknown)]
  cases u : answer (moved d.agreement t) h.review h.seen <;>
    cases o : (moved d.agreement t).offer <;> simp [effects,u,o]

end Dogma.Cession.Regime
