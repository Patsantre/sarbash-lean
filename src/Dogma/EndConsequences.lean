import Dogma.EndConsequencesPayments

set_option autoImplicit false
namespace Dogma.EndConsequences
open EndScope


inductive Check where
  | ending | trace | link | receipt | excess
  deriving DecidableEq, Repr

def problems (f : File) : List Check :=
  (if (targets f.pact f.part f.cut).isNone then [.ending] else []) ++
  (if !Trace.ordered f.history then [.trace] else []) ++
  (if !(entries f).all (fun e => Advance.settled (instalment f e) f.part e)
    then [.link] else []) ++
  (if total (entries f) == 0 then [.receipt] else []) ++
  (if decide (f.price.units < total (entries f)) then [.excess] else [])

def Problem (f : File) : Check → Prop
  | .ending => ¬∃ n, Changes f.pact f.part f.cut n
  | .trace => ¬Trace.Admissible f.history
  | .link => ∃ e, PriorPayment f e ∧ ¬Advance.Belongs (instalment f e) f.part e
  | .receipt => Received f.price f.pact.effective (prior f.history f.pact.effective) 0
  | .excess => ∃ n, Received f.price f.pact.effective (prior f.history f.pact.effective) n ∧
      f.price.units < n

theorem problems_iff (f q) : q ∈ problems f ↔ Problem f q := by
  have cut (p : Bool) (a : Check) : q ∈ (if p then [a] else []) ↔ p = true ∧ q = a :=
    by cases p <;> simp
  have none (v : Option Nat) : v.isNone = true ↔ ¬∃ n, v = some n := by cases v <;> simp
  simp only [problems,Joint.append,cut]
  have neg (b : Bool) : (!b) = true ↔ ¬b = true := by cases b <;> decide
  simp only [neg,none,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    Trace.ordered_iff,entries_iff,Advance.attached,targets_iff]
  cases q <;> simp [Problem,← received]



def ending (a : Agreement) (u : Part) (t : Moment) (i : Inquiry) : Option (Nat × Report) :=
  (targets a u t).map fun n => (n,inspect i ((clauses a u).head?.bind Prod.snd))

def Sole (a : Agreement) (u : Part) (w : Option Bool) :=
  clauses a u = [((u.debt,u.units),w)]

theorem ending_iff (a u t i n r) :
    ending a u t i = some (n,r) ↔ Changes a u t n ∧
      ∃ w, Sole a u w ∧ inspect i w = r := by
  constructor
  · unfold ending
    cases h : targets a u t with
    | none => intro z; cases z
    | some m =>
      intro z
      cases z
      have ch := (targets_iff ..).mp h
      obtain ⟨w,g⟩ := (oneClause ..).mp ch.1
      exact ⟨ch,w,g,by rw [g]; rfl⟩
  · rintro ⟨ch,w,g,rfl⟩
    unfold Sole at g
    rw [ending,(targets_iff ..).mpr ch,g]
    rfl

structure Result where
  remaining : Nat
  payments : List Payment
  paid : Nat
  report : Report
  deriving DecidableEq, Repr

def evaluate (f : File) (i : Inquiry) : Option Result :=
  if valid f then (ending f.pact f.part f.cut i).map fun p =>
    ⟨p.1,entries f,total (entries f),p.2⟩
  else none

def Established (f : File) (i : Inquiry) (z : Result) :=
  Changes f.pact f.part f.cut z.remaining ∧ Accounted f z.paid ∧
  z.payments = entries f ∧ ∃ w, Sole f.pact f.part w ∧ inspect i w = z.report

theorem evaluate_iff (f i z) : evaluate f i = some z ↔ Established f i z := by
  constructor
  · unfold evaluate
    split
    · next ok =>
      cases h : ending f.pact f.part f.cut i with
      | none => intro e; cases e
      | some p =>
        rcases p with ⟨n,r⟩
        intro e
        cases e
        have a := (ending_iff ..).mp h
        exact ⟨a.1,(valid_iff ..).mp ⟨ok,rfl⟩,rfl,a.2⟩
    · intro e; cases e
  · rcases z with ⟨n,es,m,r⟩
    rintro ⟨ch,acc,eq,word⟩
    obtain ⟨ok,h⟩ := (valid_iff ..).mpr acc
    have g := (ending_iff ..).mpr ⟨ch,word⟩
    change es = entries f at eq
    change total (entries f) = m at h
    change ending f.pact f.part f.cut i = some (n,r) at g
    rw [evaluate,if_pos ok,g,eq,← h]
    rfl

theorem no_result_iff (f i) :
    evaluate f i = none ↔ ∃ q, q ∈ problems f := by
  have none (xs : List Check) : (∃ q, q ∈ xs) ↔ xs ≠ [] := by
    cases xs with
    | nil => simp
    | cons a as => exact iff_of_true ⟨a,.head _⟩ (by simp)
  have nil (p : Bool) (a : Check) : (if p then [a] else []) = [] ↔ ¬p = true :=
    by cases p <;> simp
  rw [none]
  simp only [problems,List.append_eq_nil,nil]
  cases h : targets f.pact f.part f.cut <;>
    simp [evaluate,ending,h,valid,and_assoc]
  rw [Nat.pos_iff_ne_zero]



structure Answer where
  returnAll : Bool
  sources : List Source
  ask : List Question
  deriving DecidableEq, Repr

def Result.alternatives (z : Result) :=
  z.report.answers.map fun b => Answer.mk b (z.report.reasons b) z.report.ask

theorem alternatives_iff (f i z) (h : evaluate f i = some z) (x ss qs) :
    Answer.mk x ss qs ∈ z.alternatives ↔
      ∃ w, Sole f.pact f.part w ∧ Permitted i w x ∧ support i w x = ss ∧
        questions i w = qs := by
  obtain ⟨_,_,_,w,g,b⟩ := (evaluate_iff ..).mp h
  have eq : (inspect i w).reasons x = support i w x := by cases x <;> rfl
  simp only [Result.alternatives,List.mem_map,Answer.mk.injEq,← b,answers_iff]
  constructor
  · rintro ⟨_,m,rfl,r,s⟩
    exact ⟨w,g,m,eq.symm.trans r,s⟩
  · rintro ⟨v,d,m,r,s⟩
    unfold Sole at g d
    rw [g] at d
    simp at d
    subst v
    exact ⟨x,m,rfl,eq.trans r,s⟩




theorem outcomes_iff (f i n m x ss qs) :
    (∃ z, evaluate f i = some z ∧ z.remaining = n ∧ z.paid = m ∧
      Answer.mk x ss qs ∈ z.alternatives) ↔
    Changes f.pact f.part f.cut n ∧ Accounted f m ∧
      ∃ w, Sole f.pact f.part w ∧ (∃ j v, Completion i w j v ∧ Permitted j v x) ∧
        support i w x = ss ∧ questions i w = qs := by
  simp only [← complete_answers,answers_iff]
  constructor
  · rintro ⟨z,h,rfl,rfl,a⟩
    have g := (evaluate_iff ..).mp h
    exact ⟨g.1,g.2.1,(alternatives_iff _ _ _ h ..).mp a⟩
  · rintro ⟨ch,acc,w,sole,ok,src,ask⟩
    let z : Result := ⟨n,entries f,m,inspect i w⟩
    have h : evaluate f i = some z :=
      (evaluate_iff ..).mpr ⟨ch,acc,rfl,w,sole,rfl⟩
    exact ⟨z,h,rfl,rfl,(alternatives_iff _ _ _ h ..).mpr ⟨w,sole,ok,src,ask⟩⟩

theorem fixed_ledger (f i j z y) (h : evaluate f i = some z)
    (k : evaluate f j = some y) :
    z.remaining = y.remaining ∧ z.payments = y.payments ∧ z.paid = y.paid := by
  obtain ⟨a,b,c,_⟩ := (evaluate_iff ..).mp h
  obtain ⟨d,e,g,_⟩ := (evaluate_iff ..).mp k
  have nr := Option.some.inj (((targets_iff ..).mpr a).symm.trans ((targets_iff ..).mpr d))
  exact ⟨nr,c.trans g.symm,((valid_iff ..).mpr b).2.symm.trans ((valid_iff ..).mpr e).2⟩



def indication (c : After) : Channel → Option Bool
  | .direct => c.statute
  | .inferred => c.implied
  | .nature => c.inherent

def Matches (i : Inquiry) (c : After) :=
  (∀ k v, (∃ n, Rule.mk k n v ∈ i.rules) ↔ indication c k = some v) ∧
    i.lawBar = some c.restrictions.law ∧ i.natureBar = some c.restrictions.nature



def importRule (k : Channel) (v : Option Bool) : List Rule :=
  v.toList.map (fun b => ⟨k,0,b⟩)

def fromAfter (c : After) (checked : List Channel) (textComplete : Bool) : Inquiry :=
  ⟨importRule .direct c.statute ++ importRule .inferred c.implied ++
    importRule .nature c.inherent,checked,textComplete,
    some c.restrictions.law,some c.restrictions.nature⟩

theorem fromAfter_matches (c ks b) : Matches (fromAfter c ks b) c := by
  have row (k n x j o) : Rule.mk k n x ∈ importRule j o ↔
      k = j ∧ n = 0 ∧ o = some x := by
    cases o <;> simp [importRule,Option.toList,eq_comm]
  refine ⟨?_,rfl,rfl⟩
  intro k v
  cases k <;> simp [fromAfter,Joint.append,row,indication]

theorem constraints_iff (i c) (h : Matches i c) (w x) :
    Permitted i w x ↔ Constraint {c with terms := w} true x := by
  constructor
  · rintro ⟨a,b⟩
    have g (k v) (d : indication c k = some v) : v = x := by
      obtain ⟨n,e⟩ := (h.1 k v).mpr d
      exact a ⟨k,n,v⟩ e
    exact ⟨g .direct,g .inferred,g .nature,fun _ l t =>
      b (h.2.1.trans (congrArg some l)) (h.2.2.trans (congrArg some t))⟩
  · rintro ⟨d,m,n,a⟩
    constructor
    · rintro ⟨k,id,v⟩ e
      have g := (h.1 k v).mp ⟨id,e⟩
      cases k
      · exact d v g
      · exact m v g
      · exact n v g
    · intro l t
      exact a rfl (Option.some.inj (h.2.1.symm.trans l))
        (Option.some.inj (h.2.2.symm.trans t))

theorem evidence_eq (a b : Evidence) (h : ∀ x, x ∈ a.options ↔ b.allows x = true) :
    a = b := by
  have f := h false
  have t := h true
  clear h
  cases a <;> cases b <;> simp_all [Evidence.option_iff,Evidence.allows]



theorem same_rules (i : Inquiry) (w : Option Bool) (rs : List Rule)
    (h : ∀ r, r ∈ rs ↔ r ∈ i.rules) :
    (inspect {i with rules := rs} w).answers = (inspect i w).answers ∧
    ∀ x s, s ∈ (inspect {i with rules := rs} w).reasons x ↔
           s ∈ (inspect i w).reasons x := by
  constructor
  · unfold Report.answers
    apply congrArg Evidence.options
    apply evidence_eq
    intro x
    rw [← Evidence.option_iff]
    change x ∈ (inspect {i with rules := rs} w).answers ↔ x ∈ (inspect i w).answers
    simp only [answers_iff,Permitted,h]
  · intro x s
    cases s <;> simp [reasons_iff,Cites,h]

theorem agreed (a u t i n r c) (h : ending a u t i = some (n,r)) (g : Matches i c) :
    r.evidence = agreedEffect a u t c := by
  obtain ⟨ch,w,sole,rfl⟩ := (ending_iff ..).mp h
  apply evidence_eq
  intro x
  change x ∈ (inspect i w).answers ↔ _
  unfold Sole at sole
  rw [answers_iff,constraints_iff i c g,agreedEffect_iff,sole,(targets_iff ..).mpr ch]
  rfl

theorem legacy (f i z c) (h : evaluate f i = some z) (g : Matches i c) :
    z.report.evidence = agreedEffect f.pact f.part f.cut c := by
  obtain ⟨ch,_,_,w⟩ := (evaluate_iff ..).mp h
  exact agreed _ _ _ i z.remaining _ c ((ending_iff ..).mpr ⟨ch,w⟩) g

def project (z : Result) := (z.remaining,z.report.evidence)




theorem each_payment_iff (f i z c) (h : evaluate f i = some z) (g : Matches i c) (e) :
    e ∈ z.payments ↔ e ∈ f.history ∧
      Advance.decideReturn (instalment f e) f.part e f.cut c = some (project z) := by
  obtain ⟨ch,acc,es,_⟩ := (evaluate_iff ..).mp h
  rw [es,entries_iff,project,Advance.determine]
  constructor
  · intro p
    exact ⟨p.1,acc.2.1 e p,ch,(legacy _ _ _ _ h g).symm⟩
  · rintro ⟨m,b,_⟩
    have a := (Advance.attached ..).mpr b
    simp only [Advance.settled,Bool.and_eq_true] at a
    have time : e.time.earlier f.pact.effective = true := a.2
    have money : f.price.direct e = true := a.1.1.1.1.2
    exact ⟨m,(Moment.before_iff ..).mp time,(direct_iff ..).mp money⟩

theorem once_in_result (f i z) (h : evaluate f i = some z) (e) (m : e ∈ z.payments) :
    total (without e.uid z.payments) + e.what.units = z.paid ∧
    0 < e.what.units ∧ z.paid ≤ f.price.units := by
  obtain ⟨_,acc,es,_⟩ := (evaluate_iff ..).mp h
  rw [es] at m ⊢
  have p := (entries_iff ..).mp m
  exact ⟨counted_once _ _ acc _ p,p.2.2.2.2.2,acc.2.2.2.2⟩

def single (d : Advance.Reference) (u : Part) (e : Payment) (t : Moment) : File :=
  ⟨u,d.pact,t,d.delivery,d.segment,d.price,[e]⟩

theorem single_iff (d : Advance.Reference) (u e t)
    (p : d.paid = e) (full : e.what.units = d.price.units) :
    valid (single d u e t) = true ↔ Advance.Belongs d u e := by
  have same : instalment (single d u e t) e = d := by
    simp only [instalment,single,full]
    rw [← p]
  have rel (h : Advance.Belongs d u e) : relevant d.price d.pact.effective e = true := by
    have a := (Advance.attached ..).mpr h
    simp only [Advance.settled,Bool.and_eq_true] at a
    exact (Bool.and_eq_true ..).mpr ⟨a.2,a.1.1.1.1.2⟩
  unfold valid
  cases he : relevant d.price d.pact.effective e with
  | false =>
    have miss : entries (single d u e t) = [] := by simp [entries,single,List.filter,he]
    simp [miss,total,show ¬Advance.Belongs d u e from fun h => by rw [rel h] at he; cases he]
  | true =>
    have hit : entries (single d u e t) = [e] := by simp [entries,single,List.filter,he]
    have pos : 0 < e.what.units := by
      simp only [relevant,Bool.and_eq_true,Bond.direct,decide_eq_true_eq] at he
      exact he.2.2
    have ord : Trace.ordered (single d u e t).history = true := rfl
    rw [hit,ord]
    simp [total,same,pos,Advance.attached]
    simp [single,full]



def replay (d : Advance.Reference) (u : Part) (e : Payment) (t : Moment) (i : Inquiry) :=
  if d.paid == e && e.what.units == d.price.units
  then (evaluate (single d u e t) i).map project
  else none

theorem replay_eq (d u e t i c) (g : Matches i c) :
    replay d u e t i = Advance.decideReturn d u e t c := by
  by_cases h : Advance.Belongs d u e
  · have q := (Advance.attached ..).mpr h
    obtain ⟨_,_,_,_,_,_,_,_,p,_,_,_,_,_,full,_⟩ := (Advance.attached ..).mp q
    have k := (single_iff d u e t p full).mpr h
    rw [replay,if_pos (by simp [p,full]),evaluate,if_pos k]
    change ((ending d.pact u t i).map _).map _ = _
    cases ht : targets d.pact u t with
    | none => simp [ending,Advance.decideReturn,q,ht]
    | some n =>
      let r := inspect i ((clauses d.pact u).head?.bind Prod.snd)
      have y : ending d.pact u t i = some (n,r) := by rw [ending,ht]; rfl
      have m := agreed _ _ _ _ _ _ _ y g
      rw [y]
      simp [Advance.decideReturn,q,ht,project,m]
  · have fail : Advance.decideReturn d u e t c = none := by
      simp [Advance.decideReturn,Advance.attached,h]
    rw [fail,replay]
    split
    · next both =>
      simp only [Bool.and_eq_true,beq_iff_eq] at both
      simp [evaluate,single_iff d u e t both.1 both.2,h]
    · rfl

end Dogma.EndConsequences
