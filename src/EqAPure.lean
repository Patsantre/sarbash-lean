import EqA



set_option autoImplicit false
namespace Compare.A
open Life Life.Model

def transferFact (t : Terms) : Fact → Prop
  | .opened | .agreed .. | .creditorConsent | .noticeReceived .. | .releaseDeclined .. => True
  | .noticeSent _ who => who = t.creditor
  | _ => False

def Pure (i : Input) : Prop :=
  (∀ e ∈ visible i.raw, transferFact i.raw.terms e.fact) ∧
  (∀ e ∈ visible i.raw, (∀ l, i.rules.link = some l → l.call ≠ e.id) ∧
    (∀ r ∈ i.rules.reimbursements, r.payment ≠ e.id))

private theorem onlyRows {t : Terms} {p : Rules} {xs : List Event}
    (unmarked : ∀ e ∈ xs, (∀ l, p.link = some l → l.call ≠ e.id) ∧
      ∀ r ∈ p.reimbursements, r.payment ≠ e.id) :
    markFaults t p xs = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have denyCall : p.link.any (fun l => l.call == x.id) = false := by
      cases h : p.link with
      | none => rfl
      | some l => simp [Option.any,(unmarked x (.head ..)).1 l h]
    have denyPay : p.reimbursements.any (fun r => r.payment == x.id) = false := by
      apply Bool.eq_false_iff.mpr
      rw [ne_eq,List.any_eq_true]
      rintro ⟨r,m,h⟩
      exact (unmarked x (.head ..)).2 r m ((beq_iff_eq _ _).mp h)
    simp [markFaults,markFault,denyCall,denyPay,ih (fun e he => unmarked e (.tail x he))]

private theorem slice_ok {h : History} (c : Timeline.Canonical h) :
    Ledger.checkSlice h (some h.asOf) = none := by
  have dis : Ledger.distinct h.terms = true := by
    simpa [Ledger.distinct,Timeline.Distinct,and_assoc] using c.valid.distinct
  have ne : h.events.isEmpty = false := (Transfer.nonemptyIff _).mpr
    (by obtain ⟨o,r,e,_⟩ := c.valid.opened; rw [e]; exact ⟨o,.head ..⟩)
  have bad (xs : List Event) (ok : ∀ x ∈ xs, x ∈ h.events) :
      xs.find? (fun x => x.debt != h.terms.debt || h.asOf < x.day) = none := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have m := ok x (.head ..)
      have no := Nat.not_lt.mpr (c.horizon _ m)
      simp [List.find?_cons,c.valid.debt m,no,ih (fun y hy => ok y (.tail _ hy))]
  simp [Ledger.checkSlice,dis,ne,bad h.events (fun _ m => m),Option.any]

private theorem safeRow {t : Terms} {x : Event} {b : Ledger.Book}
    (g : Timeline.GoodAt t b.events x) : Ledger.gate b x = none := by
  have fresh : x.id ∉ b.ids := by
    intro bad
    obtain ⟨y,my,eq⟩ := List.mem_map.mp bad
    exact g.fresh y my eq
  have before : b.events.all (fun y => Life.before y x) = true := List.all_eq_true.mpr g.ordered
  have blank : b.entries.isEmpty = true ↔ b.events = [] := by
    unfold Ledger.Book.events
    cases b.entries <;> simp [List.isEmpty]
  simp only [Ledger.gate,if_neg fresh,blank, g.start,before]
  split <;> simp_all only [↓reduceIte]

private theorem payless {h : History} (c : Timeline.Canonical h)
    (no : ∀ x ∈ h.events, transferFact h.terms x.fact) (p : Rules)
    (xs : List Event) (b : Ledger.Book) (full : h.events = b.events ++ xs)
    (cap : b.remaining = h.terms.principal) (used : b.creditedBy .surety = 0) :
    ∃ last, Steps h.terms (qualify p) b xs last ∧
      last.remaining = h.terms.principal ∧ last.creditedBy .surety = 0 := by
  induction xs generalizing b with
  | nil => exact ⟨b,.done _,cap,used⟩
  | cons x xs ih =>
    have g := c.valid.atRow _ _ _ full
    have f := no x (by rw [full]; exact List.mem_append_of_mem_right _ (.head ..))
    let b' := b.post x .unchanged
    have unchanged : Ledger.classify h.terms (qualify p) b x = .ok .unchanged := by
      cases eq : x.fact <;> simp [eq,transferFact] at f <;> simp [Ledger.classify,eq]
    have step : Ledger.step h.terms (qualify p) b x = .ok b' := by
      rw [Ledger.step,safeRow g,unchanged]
      rfl
    have full' : h.events = b'.events ++ xs := by
      rw [full,Ledger.events_post,List.append_assoc]
      rfl
    have used' : b'.creditedBy .surety = 0 := by
      unfold Ledger.Book.creditedBy at used ⊢
      simp [b',Ledger.Book.post,Ledger.total_append,used,Ledger.total,Ledger.Line.creditedBy]
      <;> exact used
    obtain ⟨last,steps,ok,spent⟩ := ih b' full' cap used'
    exact ⟨last,.next step steps,ok,spent⟩

private theorem appendOne {α : Type} (l : List α) (x y : α) :
    y ∈ l ++ [x] ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.cons_append,List.mem_cons,ih,List.mem_cons]
    exact or_left_comm

private def Recorded (xs : List Event) (s : Timeline.Slot) (m : Option Event) : Prop :=
  ∀ e, m = some e ↔ e ∈ xs ∧ Timeline.slot e.fact = some s

private theorem record_new {t : Terms} {xs : List Event} {e : Event}
    (g : Timeline.GoodAt t xs e) {s : Timeline.Slot} {m : Option Event}
    (r : Recorded xs s m) (new : Timeline.slot e.fact = some s) :
    m = none ∧ Recorded (xs ++ [e]) s (some e) := by
  have no : ∀ x ∈ xs, Timeline.slot x.fact ≠ some s := fun x hx => g.single x hx s new
  constructor
  · cases m with
    | none => rfl
    | some x =>
      obtain ⟨hx,sx⟩ := (r x).mp rfl
      exact False.elim (no x hx sx)
  intro x
  rw [appendOne]
  constructor
  · intro h; cases h; exact ⟨Or.inl rfl,new⟩
  rintro ⟨rfl | m,h⟩
  · rfl
  exact False.elim (no _ m h)

private theorem record_keep {xs : List Event} {e : Event}
    {s : Timeline.Slot} {m : Option Event}
    (r : Recorded xs s m) (diff : Timeline.slot e.fact ≠ some s) :
    Recorded (xs ++ [e]) s m := by
  intro x
  rw [r,appendOne]
  constructor
  · exact fun ⟨m,h⟩ => ⟨Or.inr m,h⟩
  rintro ⟨rfl | m,h⟩
  · contradiction
  exact ⟨m,h⟩

private def frame (o : Event) (a v : Option Event) : Surety.Frame :=
  {opening := some o,agreement := a,releaseDeclined := v}

private theorem matched {t : Terms} {xs : List Event} {e : Event} (g : Timeline.GoodAt t xs e)
    {ag : Option Event} (rec : Recorded xs .agreement ag) {id : Nat}
    (route : (⟨id,.agreement⟩ : Timeline.Link) ∈ Timeline.links e.fact ∨
      (⟨id,.releaseOffer⟩ : Timeline.Link) ∈ Timeline.links e.fact) :
    Surety.need e ag id = .ok () := by
  rcases route with m | m <;> obtain ⟨_,x,hx,hid,kind⟩ := g.targets _ m
  all_goals
    have slot : Timeline.slot x.fact = some .agreement := by
      cases fx : x.fact <;> simp [Timeline.matchesTarget,fx] at kind <;> simp [fx,Timeline.slot]
    change x.id = id at hid
    simp [Surety.need,Surety.sameId,(rec x).mpr ⟨hx,slot⟩,hid,Option.any]

private theorem nextFrame {t : Terms} {xs past : List Event} {e : Event}
    (o : Event) {ag v : Option Event} (distinct : Timeline.Distinct t)
    (g : Timeline.GoodAt t xs e) (already : xs ≠ [])
    (eq : ∀ y, y ∈ past ↔ y ∈ xs)
    (a : Recorded xs .agreement ag) (r : Recorded xs .refusal v)
    (history : ∀ x ∈ xs, transferFact t x.fact) (only : transferFact t e.fact) :
    ∃ ag' v', Surety.step t past (frame o ag v) e = .ok (frame o ag' v') ∧
      Recorded (xs ++ [e]) .agreement ag' ∧ Recorded (xs ++ [e]) .refusal v' := by
  have fresh : past.any (fun x => x.id == e.id) = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,List.any_eq_true]
    rintro ⟨x,m,h⟩
    exact g.fresh x ((eq _).mp m) ((beq_iff_eq _ _).mp h)
  obtain ⟨y,head⟩ : ∃ y, past.head? = some y := by
    cases h : past with
    | nil =>
      rw [h] at eq
      cases xs with
      | nil => contradiction
      | cons x l => exact False.elim (List.not_mem_nil x ((eq x).mpr (.head ..)))
    | cons y _ => exact ⟨y,rfl⟩
  have first := g.ordered y ((eq _).mp (hdMem head))
  have notOpen := mt g.start.mp already
  cases f : e.fact <;> simp [f,transferFact] at only
  case opened => contradiction
  case agreed =>
    obtain ⟨h,new⟩ := record_new g a (by rw [f];rfl)
    subst ag
    refine ⟨_,_,?_,new,record_keep r (by rw [f];simp [Timeline.slot])⟩
    simp [Surety.step,fresh,head,first,f,frame,Surety.single,pure,Except.pure,bind,Except.bind]
  case creditorConsent =>
    refine ⟨_,_,?_,record_keep a (by rw [f];simp [Timeline.slot]),
      record_keep r (by rw [f];simp [Timeline.slot])⟩
    simp [Surety.step,fresh,head,first,f,frame,pure,Except.pure,bind,Except.bind]
  case noticeSent id who =>
    have link := matched g a (id := id) (Or.inl (by rw [f]; exact .head ..))
    refine ⟨_,_,?_,record_keep a (by rw [f];simp [Timeline.slot]),
      record_keep r (by rw [f];simp [Timeline.slot])⟩
    simp [Surety.step,fresh,head,first,f,frame,link,only,distinct.2.2.1,pure,Except.pure,bind,Except.bind]
  case noticeReceived id =>
    obtain ⟨_,x,m,hx,k⟩ := g.targets ⟨id,.notice⟩ (by rw [f]; exact .head ..)
    have dispatch : past.any (fun x => x.id == id && match x.fact with
        | .noticeSent _ who => who != t.surety
        | _ => false) = true := by
      refine List.any_eq_true.mpr ⟨x,(eq _).mpr m,?_⟩
      change x.id = id at hx
      cases hx' : x.fact <;> simp [hx',Timeline.matchesTarget] at k
      have prior := history x m
      simp [hx',transferFact] at prior
      simp [hx,prior,distinct.2.2.1]
    refine ⟨_,_,?_,record_keep a (by rw [f];simp [Timeline.slot]),
      record_keep r (by rw [f];simp [Timeline.slot])⟩
    simp [Surety.step,fresh,head,first,f,frame,Surety.sameId,Option.any,dispatch,pure,Except.pure,bind,Except.bind]
    <;> simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at dispatch
    <;> exact dispatch
  case releaseDeclined id effective =>
    have link := matched g a (id := id) (Or.inr (by rw [f]; exact .head ..))
    obtain ⟨h,new⟩ := record_new g r (by rw [f];rfl)
    subst v
    refine ⟨_,_,?_,record_keep a (by rw [f];simp [Timeline.slot]),new⟩
    simp [Surety.step,fresh,head,first,f,frame,Surety.single,link,pure,Except.pure,bind,Except.bind]


private theorem scan_rest {h : History} (c : Timeline.Canonical h) (o : Event)
    (only : ∀ x ∈ h.events, transferFact h.terms x.fact)
    (ys front past : List Event) (full : h.events = front ++ ys) (ne : front ≠ [])
    (same : ∀ y, y ∈ past ↔ y ∈ front) (ag v : Option Event)
    (a : Recorded front .agreement ag) (r : Recorded front .refusal v) :
    ∃ ag' v', Surety.scan h.terms past (frame o ag v) ys = .ok (frame o ag' v') ∧
      Recorded h.events .agreement ag' := by
  induction ys generalizing front past ag v with
  | nil =>
    rw [List.append_nil] at full
    exact ⟨ag,v,rfl,full.symm ▸ a⟩
  | cons x xs ih =>
    have pre : ∀ y ∈ front, transferFact h.terms y.fact :=
      fun y m => only y (by rw [full];exact List.mem_append_of_mem_left _ m)
    have cur := only x (by rw [full];exact List.mem_append_of_mem_right _ (.head ..))
    obtain ⟨aa,vv,step,an,rn⟩ :=
      nextFrame o c.valid.distinct (c.valid.atRow _ _ _ full) ne same a r pre cur
    have eq' : h.events = (front ++ [x]) ++ xs := by rw [full,List.append_assoc];rfl
    have more : ∀ y, y ∈ x :: past ↔ y ∈ front ++ [x] := by
      intro y; rw [List.mem_cons,appendOne,same]
    obtain ⟨b,d,scan,last⟩ := ih _ _ eq'
      (by cases front <;> simp) more _ _ an rn
    refine ⟨b,d,?_,last⟩
    rw [Surety.scan,step]
    exact scan

private theorem scan_ok {h : History} (c : Timeline.Canonical h)
    (only : ∀ x ∈ h.events, transferFact h.terms x.fact) :
    ∃ o ag v, Surety.scan h.terms [] {} (visible h) = .ok (frame o ag v) ∧
      Recorded h.events .agreement ag := by
  obtain ⟨o,r,full,f,_⟩ := c.valid.opened
  have start : Surety.step h.terms [] {} o = .ok (frame o none none) := by
    simp [Surety.step,frame,f,pure,Except.pure,bind,Except.bind,Surety.single]
  obtain ⟨a,d,scan,last⟩ := scan_rest c o only r [o] [o] full (by simp) (fun _ => Iff.rfl)
    none none (by simp [Recorded,f,Timeline.slot]) (by simp [Recorded,f,Timeline.slot])
  refine ⟨o,a,d,?_,last⟩
  rw [visible_all c,full,Surety.scan,start]
  exact scan

private theorem find_id {x : Event} (xs : List Event) (m : x ∈ xs)
    (unique : ∀ y ∈ xs, y.id = x.id → y = x) :
    xs.find? (fun e => e.id == x.id) = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.find?_cons]
    by_cases eq : y.id = x.id
    · rw [unique y (.head ..) eq]; simp
    have mem : x ∈ ys := by
      rcases List.mem_cons.mp m with rfl | h
      · contradiction
      exact h
    have no : (y.id == x.id) = false := by simp [eq]
    rw [no]
    exact ih mem (fun z hz => unique z (.tail _ hz))

private theorem anchor {h : History} (c : Timeline.Canonical h)
    (only : ∀ x ∈ h.events, transferFact h.terms x.fact)
    {a x : Event} (ma : a ∈ h.events) (sa : Timeline.slot a.fact = some .agreement)
    (mx : x ∈ h.events) (src : (∃ s o, x.fact = .agreed .creditorAndIncoming s o) ∨
       (∃ d, x.fact = .noticeReceived d)) : Surety.timeAnchor h a x = true := by
  rcases src with ⟨s,o,hx⟩ | ⟨d,hx⟩
  · have eq := c.valid.single ma mx sa (by rw [hx];rfl)
    rw [eq]; simp [Surety.timeAnchor]
  obtain ⟨n,mn,nid,nx,kind⟩ := c.valid.resolve mx (r := ⟨d,.notice⟩) (by rw [hx]; exact .head ..)
  have notice : ∃ i, n.fact = .noticeSent i h.terms.creditor := by
    have no := only n mn
    cases hn : n.fact <;> simp [Timeline.matchesTarget,hn] at kind
    simp [hn,transferFact] at no
    exact ⟨_,by rw [no]⟩
  obtain ⟨i,ns⟩ := notice
  obtain ⟨b,mb,bid,bn,target⟩ := c.valid.resolve mn (r := ⟨i,.agreement⟩) (by rw [ns];exact .head ..)
  have sb : Timeline.slot b.fact = some .agreement := by
    cases hb : b.fact <;> simp [Timeline.matchesTarget,hb] at target <;> rfl
  have equal := c.valid.single ma mb sa sb
  subst b
  have order : before a x = true := by simp [before,Day] at bn nx ⊢; omega
  change a.id = i at bid
  change n.id = d at nid
  unfold Surety.timeAnchor
  split
  · rfl
  rw [order,hx]
  simp only [Bool.true_and,visible_all c,List.any_eq_true]
  exact ⟨n,mn,by simp [nid,bid,ns,nx]⟩

private theorem goodTransfer {h : History} (c : Timeline.Canonical h)
    (only : ∀ x ∈ h.events, transferFact h.terms x.fact) (p : Rules) (b : Ledger.Book)
    {ag : Option Event} (a : Recorded h.events .agreement ag)
    {id k : Nat} {left : Option Bool} (live : change (debt h p) = .effective id k left) :
    ∃ x y, ag = some x ∧ Surety.start? h (facts h p b true) = some y ∧
      x.id = id ∧ Surety.timeAnchor h x y = true := by
  obtain ⟨pact,y,head,my,_,_,kind,how⟩ := activation (unknownLeft _ _ _ _ live).1
  rw [live] at how
  obtain ⟨i,j,_⟩ := Life.Surety.Transfer.effective.inj how
  obtain ⟨x,mx,_,_,src,fx⟩ := (pact_iff h pact).mp (hdMem head)
  have slot : Timeline.slot x.fact = some .agreement := by rw [fx];rfl
  refine ⟨x,y,(a x).mpr ⟨mx,slot⟩,?_,?_,anchor c only mx slot my kind⟩
  · simp only [Surety.start?,facts,live,j,visible_all c]
    exact find_id _ my (fun z mz => c.valid.unique mz my)
  · rw [i,src];rfl

private theorem four {t : Terms} (d : Timeline.Distinct t) :
    [t.creditor,t.original,t.incoming,t.surety].eraseDups.length = 4 := by
  obtain ⟨a,b,c,e,f,g⟩ := d
  have no {x y : Nat} (h : x ≠ y) : (y == x) = false := by simp [Ne.symm h]
  simp [List.eraseDups,List.eraseDups.loop,List.elem,no a,no b,no c,no e,no f,no g]

private theorem validates {h : History} (c : Timeline.Canonical h)
    (only : ∀ x ∈ h.events, transferFact h.terms x.fact) (p : Rules) (b : Ledger.Book)
    (rest : b.remaining = h.terms.principal) (used : b.creditedBy .surety = 0) :
    ∃ v, Surety.validate h (facts h p b true) = .ok v ∧
      inspect h p (Surety.report h (facts h p b true) v) = .ok none := by
  obtain ⟨o,ag,v,scan,rec⟩ := scan_ok c only
  refine ⟨frame o ag v,?_,rfl⟩
  have main := four c.valid.distinct
  unfold Surety.validate
  simp only [main,scan,facts,used,rest]
  cases live : change (debt h p) with
  | inactive | unknown =>
    simp [frame,bind,Except.bind,pure,Except.pure,Option.getD]
  | effective id k left =>
    obtain ⟨x,y,a,st,eq,yes⟩ := goodTransfer c only p b rec live
    simp only [facts,used,rest,live] at st
    simp [frame,a,st,eq,yes,bind,Except.bind,pure,Except.pure,Option.getD]

theorem pure_checks (i : Input) (core : AInput i) (only : Pure i) : OtherChecks i := by
  let h := Timeline.project i.raw
  have can : Timeline.Canonical h := Timeline.prepared (prepared_input core)
  obtain ⟨last,rows,cap,used⟩ := payless can only.1 i.rules h.events (.initial h.terms) rfl rfl rfl
  obtain ⟨v,ok,ex⟩ := validates can only.1 i.rules last cap used
  exact ⟨onlyRows only.2,slice_ok can,last,v,none,rows,ok,ex⟩



theorem pure_iff (i : Input) (core : AInput i) (only : Pure i) :
    ∃ a d, evaluate i = .ok a ∧ runOld i.raw (close i.raw) = .ok d ∧
      Compared (oldView (encodeOld i.raw (close i.raw)) (events i.raw) d)
        (zView a.transfer) (Aligned i.raw.terms i.rules (events i.raw)) := by
  obtain ⟨d,old,bad | ⟨a,z,_,eq⟩⟩ := all_runs i core
  · obtain ⟨_,_,no⟩ := bad
    exact False.elim (no (pure_checks i core only))
  exact ⟨a,d,z,old,eq⟩

theorem pure_equivalence (i : Input) (core : AInput i)
    (only : Pure i) (law : Aligned i.raw.terms i.rules (events i.raw)) :
    ∃ a, evaluate i = .ok a ∧ obsOld i.raw (close i.raw) = .ok (zView a.transfer) ∧
      obsZ i = .ok (zView a.transfer) :=
  together i core law (pure_checks i core only)

end Compare.A
