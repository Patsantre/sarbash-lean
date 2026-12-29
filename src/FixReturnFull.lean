import FixReturnGround
set_option autoImplicit false
namespace Revision.DerivedReturn
open Life Life.Ledger Mixed

variable {i : Input} {a : Answer} {j : EventId} {g : Ground}

def regress (t : Terms) (j : EventId) (g : Ground) (paid : Money) : Claim :=
  ⟨j,.repeatRegress,t.surety,g.debtor,g.face,paid⟩


structure Full (i : Input) (a : Answer) (j : EventId) (g : Ground) : Prop where
  allRows : Founded i.story.raw.terms i.story.rules a.events j g
  expended : ∃ l, a.principal.book.lookup j = some l ∧ l.event = g.expense ∧
    repeatScope a.principal l = true
  supported : i.evidence.status g.expense .repeatRegress = .supported
  valid : candidate a.principal j .repeatRegress = .ok (regress i.story.raw.terms j g 0)
  route : (a.accounts j).chosen = some .repeatRegress
  paid : (a.accounts j).paid = g.face
  cap : capacity a.principal j = g.face
  satisfied : a.review j .repeatRegress =
    .title (regress i.story.raw.terms j g g.face) .satisfied
  notRefunded : payments i.story.rules a.events j .refund = []

theorem Full.transfers (h : Revision.evaluate i = .ok a) (v : Full i a j g)
    {e : Event} (m : e ∈ g.receipts) :
    e ∈ a.events ∧ before g.expense e = true ∧
      e.fact = .paid g.debtor i.story.raw.terms.surety g.debtor (amount e) ∧
      0 < amount e ∧ marks i.story.rules e = [⟨e.id,j,.repeatRegress⟩] := by
  rw [v.allRows.rows] at m
  obtain ⟨_,pos,l,c,w,x,y,k,fact,hit,early,src,cand,_⟩ := payment_source h m
  obtain ⟨s,found,id,_⟩ := v.expended
  cases Option.some.inj (hit.symm.trans found)
  cases Except.ok.inj (cand.symm.trans v.valid)
  rw [id] at early src
  have who := (Fact.paid.inj (src.symm.trans v.allRows.fact)).2.2.1
  obtain ⟨all,tag⟩ := List.mem_filter.mp m
  refine ⟨(List.mem_filter.mp all).1,early,by rw [who] at fact; exact fact,pos,?_⟩
  unfold linked at tag
  split at tag
  next m hm =>
    have member : m ∈ marks i.story.rules e := by rw [hm]; exact .head _
    have key : m.payment = e.id := by simpa using (List.mem_filter.mp member).2
    simp at tag
    rw [hm,← key,← tag.1,← tag.2]
  · contradiction

theorem no_competitor (h : Revision.evaluate i = .ok a)
    (key : (a.accounts j).chosen = some .repeatRegress) :
    payments i.story.rules a.events j .refund = [] := by
  apply List.filter_eq_nil.mpr
  intro x inc tag
  have opp := (payment_source (j := j) (q := .refund) h
    (List.mem_filter.mpr ⟨inc,tag⟩)).1
  rw [key] at opp
  contradiction



theorem satisfied {l : Line}
    (h : Revision.evaluate i = .ok a)
    (hit : a.principal.book.lookup j = some l)
    (pos : 0 < g.face) (doc : i.evidence.status l.event .repeatRegress = .supported)
    (cand : candidate a.principal j .repeatRegress = .ok (regress i.story.raw.terms j g 0))
    (choice : (a.accounts j).chosen = some .repeatRegress)
    (paid : (a.accounts j).paid = g.face) :
    a.review j .repeatRegress = .title (regress i.story.raw.terms j g g.face) .satisfied := by
  have path : a.choice j = some .repeatRegress := by
    rw [Answer.choice,choice]; rfl
  simp [Answer.review,Path.pool,cand,hit,path,(accepted h).2.2.2.2,doc,paid,regress,
    result,E.enforce,Claim.due,Nat.ne_of_gt pos,Option.any]




theorem full_of_filter (h : Revision.evaluate i = .ok a)
    (f : Event → Bool)
    (basis : ground i.story.raw.terms i.story.rules (a.events.filter f) j = .ok g) :
    Full i a j g := by
  have b := founded.mp basis
  have rows := b.rows.trans (payments_filter ..)
  have m := last_mem b.last
  rw [rows] at m
  have close := (List.mem_filter.mp m).1
  obtain ⟨key,_,l,c,_,_,_,_,_,hit,_,_,cand,doc⟩ := payment_source h close
  obtain ⟨inside,id⟩ := book_mem h hit
  have single := unique_source h close inside
  rw [id] at single
  have eq : l.event = g.expense := by
    have src := b.source
    rw [filter_commute,single,List.filter_cons] at src
    split at src
    · exact (List.cons.inj src).1
    · contradiction
  have fact := b.fact
  rw [← eq] at fact
  obtain ⟨scope,candidateEq,cost,le⟩ := candidate_facts (g := g) h hit fact cand
  have exactSum := (amounts h j .repeatRegress).2 key
  have bound : (a.accounts j).paid ≤ capacity a.principal j := no_overpayment h j
  have atLeast : g.face ≤ received (payments i.story.rules a.events j .repeatRegress) := by
    rw [← b.total,rows]
    exact filter_bound _ _
  have above := Nat.le_trans atLeast (Nat.le_of_eq exactSum)
  have below := Nat.le_trans (Nat.le_of_eq cost) le
  have paid := Nat.le_antisymm (Nat.le_trans bound below) above
  have cap := Nat.le_antisymm below (Nat.le_trans above bound)
  have size : l.excess = g.face := cost.symm.trans cap
  have stable : g.receipts = payments i.story.rules a.events j .repeatRegress := by
    refine rows.trans (filter_full _ _ (fun _ mem => (payment_source h mem).2.1) ?_)
    rw [← rows, b.total,exactSum,paid]
  have real : candidate a.principal j .repeatRegress = .ok (regress i.story.raw.terms j g 0) :=
    cand.trans (congrArg Except.ok (by rw [candidateEq,size]; rfl))
  exact ⟨⟨by rw [single,eq],b.fact,b.role,b.positive,stable,b.last,b.total⟩,
    ⟨l,hit,eq,scope⟩,by rw [← eq]; exact doc,real,key,paid,cap,
    satisfied h hit b.positive doc real key paid,no_competitor h key⟩

theorem full_of_ground (h : Revision.evaluate i = .ok a)
    (basis : ground i.story.raw.terms i.story.rules a.events j = .ok g) : Full i a j g := by
  have all (es : List Event) : es.filter (fun _ => true) = es := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [ih]
  exact full_of_filter h (fun _ => true) (by rw [all]; exact basis)

end Revision.DerivedReturn
