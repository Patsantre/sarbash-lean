import Transfer

set_option autoImplicit false
namespace Life.Transfer



theorem indexIff {α : Type} (f : Event → Option α) (v : α) (xs : List Event) :
    v ∈ xs.filterMap f ↔ ∃ x ∈ xs, f x = some v := by
  induction xs with
  | nil => simp [List.filterMap]
  | cons x xs ih =>
    cases h : f x with
    | none =>
      rw [List.filterMap, h]
      simp [ih, h]
    | some y =>
      rw [List.filterMap, h]
      simp [ih, h]
      rw [@eq_comm _ v y]

theorem sourceIff {α : Type} (h : History) (f : Event → Option α) (v : α) :
    v ∈ (visible h).filterMap f ↔
    ∃ x ∈ h.events, x.debt = h.terms.debt ∧ x.day ≤ h.asOf ∧ f x = some v := by
  rw [indexIff]
  simp only [visible, List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨hx,hd,ht⟩,hf⟩
    exact ⟨x,hx,hd,ht,hf⟩
  · rintro ⟨x,hx,hd,ht,hf⟩
    exact ⟨x,⟨hx,hd,ht⟩,hf⟩

theorem beforeMark (x y : Event) :
    (mark x).precedes (mark y) = before x y := rfl

theorem skipsBlock {α : Type} (f : α → Bool) (l k r : List α)
    (hk : ∀ x ∈ k, f x ≠ true) :
    (l ++ k ++ r).filter f = (l ++ r).filter f := by
  induction l with
  | nil =>
    rw [List.nil_append, List.nil_append]
    induction k with
    | nil => rfl
    | cons a k ih =>
      have ha := hk a (by simp)
      rw [List.cons_append, List.filter_cons, if_neg ha]
      exact ih (fun x hx => hk x (by simp [hx]))
  | cons a l ih =>
    rw [List.cons_append, List.cons_append, List.cons_append, List.filter_cons,
      List.filter_cons, ih]


theorem noBackdating (t : Terms) (d : Day) (p : Premises) (l k r : List Event)
    (late : ∀ x ∈ k, d < x.day ∨ x.debt ≠ t.debt) :
    evaluate ⟨t,d,l ++ k ++ r⟩ p = evaluate ⟨t,d,l ++ r⟩ p := by
  have hs : ∀ x ∈ k, (x.debt == t.debt && x.day <= d) ≠ true := by
    intro x hx
    simp only [ne_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rintro ⟨debt,time⟩
    exact (late x hx).elim (Nat.not_lt_of_le time) (fun ne => ne debt)
  simp only [evaluate, visible]
  rw [skipsBlock _ l k r hs]

theorem incompleteStops (r : Result) (lack : r.premises.complete r.asOf = false) :
    r.active = none ∧ r.original = none ∧ r.incoming = none ∧
    r.mode? = none ∧ r.comparison? = none ∧ r.moment? = none ∧ r.will? = none := by
  cases h : r.evidence.error? r.terms <;>
    simp [Result.active, Result.original, Result.incoming, Result.mode?, Result.phase,
      Result.comparison?, Result.moment?, Result.will?, h, lack]

theorem nonemptyIff {α : Type} (xs : List α) :
    xs.isEmpty = false ↔ ∃ x, x ∈ xs := by
  cases xs with
  | nil => simp [List.isEmpty]
  | cons x xs => exact ⟨fun _ => ⟨x,by simp⟩,fun _ => rfl⟩



def Delivered (e : Evidence) (a : Pact) (person : Person) : Prop :=
  ∃ d ∈ e.dispatches, ∃ r ∈ e.receipts,
    d.recipient = person ∧ d.agreement = a.src.id ∧ a.src.precedes d.src = true ∧
    d.src.id = r.dispatch ∧ d.src.precedes r.src = true

theorem deliveryIff (e : Evidence) (a : Pact) (person : Person) :
    (e.delivery a person).isEmpty = false ↔ Delivered e a person := by
  rw [nonemptyIff]
  simp only [Evidence.delivery, Evidence.sentTo, List.mem_filter, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r,hr,d,⟨hd,who⟩,⟨⟨ref,early⟩,sent⟩,received⟩
    exact ⟨d,hd,r,hr,who,ref,early,sent,received⟩
  · rintro ⟨d,hd,r,hr,who,ref,early,sent,received⟩
    exact ⟨r,hr,d,⟨hd,who⟩,⟨⟨ref,early⟩,sent⟩,received⟩

def PriorConsent (e : Evidence) (a : Pact) : Prop :=
  ∃ c ∈ e.consents, c.precedes a.src = true

theorem priorIff (e : Evidence) (a : Pact) :
    e.prior a = true ↔ PriorConsent e a := List.any_eq_true

theorem ordinaryIff (t : Terms) (p : Premises) (e : Evidence) (a : Pact) :
    ordinary t p e a = .replacement ↔
    PriorConsent e a ∧ p.contractualConsent = true ∧ Delivered e a t.creditor := by
  constructor
  · unfold ordinary
    split
    · intro h; contradiction
    split
    · intro h; contradiction
    split
    · intro h; contradiction
    split
    · intro h; contradiction
    split
    · intro h; contradiction
    intro _
    simp_all only [Bool.not_eq_true, Bool.not_eq_false, Bool.not_eq_true',
      ← priorIff, ← deliveryIff, and_self]
  · rintro ⟨prior,contractual,delivery⟩
    have hc : e.consents.isEmpty = false := by
      obtain ⟨c,hc,_⟩ := prior
      exact (nonemptyIff _).mpr ⟨c,hc⟩
    have hs : (e.sentTo t.creditor).isEmpty = false := by
      obtain ⟨d,hd,_,_,who,_⟩ := delivery
      exact (nonemptyIff _).mpr ⟨d,List.mem_filter.mpr ⟨hd,(beq_iff_eq _ _).mpr who⟩⟩
    simp [ordinary, hc, (priorIff _ _).mpr prior, contractual, hs,
      (deliveryIff _ _ _).mpr delivery]

def Ready (r : Result) : Prop :=
  r.evidence.error? r.terms = none ∧ r.premises.complete r.asOf = true ∧
  r.evidence.openings.isEmpty = false

def OrdinaryGround (r : Result) : Prop :=
  ∃ a, r.evidence.pacts.head? = some a ∧ a.route = .originalAndIncoming ∧
    PriorConsent r.evidence a ∧ r.premises.contractualConsent = true ∧
    Delivered r.evidence a r.terms.creditor

def BusinessGround (r : Result) (c : Clauses) : Prop :=
  ∃ a, r.evidence.pacts.head? = some a ∧ a.route = .creditorAndIncoming ∧
    r.terms.business = true ∧ r.evidence.clauses a = c

theorem ordinaryNotAcceptance (t : Terms) (p : Premises) (e : Evidence)
    (a : Pact) (c : Clauses) : ordinary t p e a ≠ .acceptance c := by
  unfold ordinary
  repeat' first | split | contradiction | exact nofun

theorem replacementIff (r : Result) :
    r.phase = .replacement ↔ Ready r ∧ OrdinaryGround r := by
  unfold Result.phase Ready OrdinaryGround
  cases r.evidence.error? r.terms with
  | some f => simp
  | none =>
    cases r.premises.complete r.asOf <;> cases o : r.evidence.openings.isEmpty <;>
      simp [classify,o]
    cases r.evidence.pacts.head? with
    | none => simp
    | some a =>
      cases u : a.route <;> cases r.terms.business <;> simp [u,ordinaryIff]

theorem acceptanceIff (r : Result) (c : Clauses) :
    r.phase = .acceptance c ↔ Ready r ∧ BusinessGround r c := by
  unfold Result.phase Ready BusinessGround
  cases r.evidence.error? r.terms with
  | some f => simp
  | none =>
    cases r.premises.complete r.asOf <;> cases o : r.evidence.openings.isEmpty <;>
      simp [classify,o]
    cases r.evidence.pacts.head? with
    | none => simp
    | some a =>
      cases u : a.route <;> cases r.terms.business <;> simp [u,ordinaryNotAcceptance]




def DeliveryDay (h : History) (a : Pact) (day : Day) : Prop :=
  ∃ x ∈ h.events, ∃ y ∈ h.events, x.debt = h.terms.debt ∧ y.debt = h.terms.debt ∧
    y.day = day ∧ x.fact = .noticeSent a.src.id h.terms.creditor ∧
    a.src.precedes (mark x) = true ∧ y.fact = .noticeReceived x.id ∧ before x y = true

theorem priorDay (x y : Event) (earlier : before x y = true) : x.day ≤ y.day := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at earlier
  exact earlier.elim Nat.le_of_lt (fun h => Nat.le_of_eq h.1)

theorem dispatchIff (x : Event) (d : Dispatch) :
    dispatchOf x = some d ↔
    d.src = mark x ∧ x.fact = .noticeSent d.agreement d.recipient := by
  cases d
  cases h : x.fact <;> simp [dispatchOf,h,eq_comm]

theorem receiptIff (y : Event) (r : Receipt) :
    receiptOf y = some r ↔ r.src = mark y ∧ y.fact = .noticeReceived r.dispatch := by
  cases r
  cases h : y.fact <;> simp [receiptOf,h,eq_comm]

theorem deliveryByDate (h : History) (a : Pact) :
    Delivered (collect (visible h)) a h.terms.creditor ↔
    ∃ day, DeliveryDay h a day ∧ day ≤ h.asOf := by
  constructor
  · rintro ⟨d,hd,r,hr,k,g,early,id,arrive⟩
    obtain ⟨x,hx,dx,_,fx⟩ := (sourceIff h dispatchOf d).mp hd
    obtain ⟨y,hy,dy,ty,fy⟩ := (sourceIff h receiptOf r).mp hr
    obtain ⟨mx,sent⟩ := (dispatchIff _ _).mp fx
    obtain ⟨my,got⟩ := (receiptIff _ _).mp fy
    rw [g,k] at sent
    rw [← id,mx] at got
    rw [mx] at early
    rw [mx,my,beforeMark] at arrive
    exact ⟨y.day,⟨x,hx,y,hy,dx,dy,rfl,sent,early,got,arrive⟩,ty⟩
  · rintro ⟨_,⟨x,hx,y,hy,dx,dy,rfl,sent,early,got,arrive⟩,ty⟩
    refine ⟨⟨mark x,a.src.id,h.terms.creditor⟩,?_,⟨mark y,x.id⟩,?_,rfl,rfl,early,rfl,arrive⟩
    · exact (sourceIff h dispatchOf _).mpr
        ⟨x,hx,dx,Nat.le_trans (priorDay _ _ arrive) ty,(dispatchIff _ _).mpr ⟨rfl,sent⟩⟩
    · exact (sourceIff h receiptOf _).mpr
        ⟨y,hy,dy,ty,(receiptIff _ _).mpr ⟨rfl,got⟩⟩


theorem receiptThreshold (h : History) (p : Premises) (a : Pact) (received : Day)
    (ready : Ready (evaluate h p)) (head : (evaluate h p).evidence.pacts.head? = some a)
    (route : a.route = .originalAndIncoming) (prior : PriorConsent (evaluate h p).evidence a)
    (contract : p.contractualConsent = true)
    (uniqueDay : ∀ d, DeliveryDay h a d ↔ d = received) :
    (evaluate h p).phase = .replacement ↔ received ≤ h.asOf := by
  rw [replacementIff, and_iff_right ready]
  unfold OrdinaryGround
  rw [head]
  constructor
  · rintro ⟨b,hab,_,_,_,delivered⟩
    cases Option.some.inj hab
    obtain ⟨d,hd,le⟩ := (deliveryByDate h a).mp delivered
    rwa [← (uniqueDay d).mp hd]
  · intro le
    exact ⟨a,rfl,route,prior,contract,
      (deliveryByDate h a).mpr ⟨received,(uniqueDay _).mpr rfl,le⟩⟩

theorem activeIff (r : Result) :
    r.active = some true ↔ Ready r ∧ (OrdinaryGround r ∨ ∃ c, BusinessGround r c) := by
  have h : r.active = some true ↔
      r.phase = .replacement ∨ ∃ c, r.phase = .acceptance c := by
    unfold Result.active
    cases r.phase <;> simp
  rw [h, replacementIff]
  simp only [acceptanceIff]
  constructor
  · rintro (⟨h,g⟩ | ⟨c,h,g⟩)
    · exact ⟨h,.inl g⟩
    · exact ⟨h,.inr ⟨c,g⟩⟩
  · rintro ⟨h,g | ⟨c,g⟩⟩
    · exact .inl ⟨h,g⟩
    · exact .inr ⟨c,h,g⟩

theorem exclusiveRoutes (r : Result) (c : Clauses) :
    ¬ (OrdinaryGround r ∧ BusinessGround r c) := by
  rintro ⟨⟨a,ha,ra,_⟩,⟨b,hb,rb,_⟩⟩
  cases Option.some.inj (ha.symm.trans hb)
  rw [ra] at rb
  contradiction

theorem replacementFates (r : Result) (h : r.phase = .replacement) :
    r.original = some false ∧ r.incoming = some true ∧
    r.mode? = none ∧ r.comparison? = none := by
  simp [Result.original,Result.incoming,Result.active,Result.mode?,Result.comparison?,h]

theorem comparisonGate (r : Result) (c : Clauses) :
    r.comparison? = some c ↔
    r.phase = .acceptance c ∧ c.allowed = true ∧ resolve r.premises c ≠ .releaseOpen := by
  unfold Result.comparison?
  cases r.phase <;> simp
  rename_i b
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨h,rfl⟩


theorem businessRoles (r : Result) (c : Clauses) (h : r.phase = .acceptance c) :
    r.parties? = some ⟨r.terms.creditor,r.terms.incoming⟩ ∧
    r.will? = some ⟨true,true,false,true⟩ ∧
    r.incoming = some true ∧ r.moment? = none := by
  obtain ⟨_,a,head,route,business,_⟩ := (acceptanceIff _ _).mp h
  simp [Result.parties?,head,Pact.parties,route,Result.will?,h,Evidence.will,business,
    Result.incoming,Result.active,Result.moment?]

theorem ordinaryRoles (r : Result) (h : r.phase = .replacement) :
    r.parties? = some ⟨r.terms.original,r.terms.incoming⟩ ∧
    r.will? = some ⟨true,true,true,false⟩ ∧ r.moment? = some (true,true) := by
  obtain ⟨_,a,head,route,prior,_,delivery⟩ := (replacementIff _).mp h
  have hc : r.evidence.consents.isEmpty = false := by
    obtain ⟨c,mem,_⟩ := prior
    exact (nonemptyIff _).mpr ⟨c,mem⟩
  simp [Result.parties?,head,Pact.parties,route,Result.will?,h,Evidence.will,hc,
    Result.moment?,Evidence.timing,(priorIff _ _).mpr prior,(deliveryIff _ _ _).mpr delivery,
    moment]

theorem waitingEvidence (r : Result) (a : Pact) (ready : Ready r)
    (head : r.evidence.pacts.head? = some a) (route : a.route = .originalAndIncoming)
    (prior : PriorConsent r.evidence a) (contract : r.premises.contractualConsent = true)
    (pending : ¬ Delivered r.evidence a r.terms.creditor) :
    (r.phase = .waitingDispatch ∨ r.phase = .waitingReceipt) ∧
    r.moment? = some (false,true) ∧ r.original = some true ∧ r.incoming = some false := by
  obtain ⟨valid,complete,opened⟩ := ready
  have hc : r.evidence.consents.isEmpty = false := by
    obtain ⟨c,mem,_⟩ := prior
    exact (nonemptyIff _).mpr ⟨c,mem⟩
  have empty : (r.evidence.delivery a r.terms.creditor).isEmpty = true := by
    rw [← deliveryIff] at pending
    exact (Bool.not_eq_false _).mp pending
  cases sent : (r.evidence.sentTo r.terms.creditor).isEmpty <;>
    simp [Result.moment?,Result.original,Result.incoming,Result.active,Result.phase,
      valid,complete,classify,opened,head,route,ordinary,hc,(priorIff _ _).mpr prior,
      contract,sent,empty,Evidence.timing,moment]

theorem headMem {α : Type} {xs : List α} {x : α} (h : xs.head? = some x) : x ∈ xs := by
  cases xs <;> simp_all

theorem activeSource (h : History) (p : Premises)
    (active : (evaluate h p).active = some true) :
    ∃ x ∈ h.events, x.debt = h.terms.debt ∧ x.day ≤ h.asOf ∧
      (evaluate h p).activation? = some (mark x) ∧
      ((∃ s o, x.fact = .agreed .creditorAndIncoming s o) ∨
       (∃ d, x.fact = .noticeReceived d)) := by
  obtain ⟨ready,g | ⟨c,g⟩⟩ := (activeIff _).mp active
  · have phase := (replacementIff _).mpr ⟨ready,g⟩
    obtain ⟨a,head,_,_,_,delivered⟩ := g
    have live := (deliveryIff _ _ _).mpr delivered
    cases hr : (evaluate h p).evidence.delivery a (evaluate h p).terms.creditor with
    | nil => simp [hr,List.isEmpty] at live
    | cons r rs =>
      have m : r ∈ (evaluate h p).evidence.delivery a (evaluate h p).terms.creditor :=
        by rw [hr]; simp
      obtain ⟨x,hx,dx,tx,fx⟩ := (sourceIff h receiptOf r).mp (List.mem_filter.mp m).1
      obtain ⟨mx,got⟩ := (receiptIff _ _).mp fx
      refine ⟨x,hx,dx,tx,?_,.inr ⟨_,got⟩⟩
      rw [Result.activation?,phase]
      simp [head,hr,mx]
  · have phase := (acceptanceIff _ _).mpr ⟨ready,g⟩
    obtain ⟨a,head,route,_,_⟩ := g
    obtain ⟨x,hx,dx,tx,fx⟩ := (sourceIff h pactOf a).mp (headMem head)
    refine ⟨x,hx,dx,tx,?_⟩
    cases ex : x.fact <;> simp [pactOf,ex] at fx
    subst a
    simp [Result.activation?,phase,head,ex,← route]

end Life.Transfer
