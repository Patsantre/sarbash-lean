import Dogma.EstateHistoryEstate





set_option autoImplicit false

namespace Dogma.Personal.Transfer.Heirs.HeirPortion
open Promise
open History (Line Amounts)

structure Input where
  h : History.Input
  otherD : List (Item Delivery) := []

  separate : Option Cover := none

def other (a : Input) (b : Line) : History.Input :=
  {a.h with
    main := b, second := none, direct := a.otherD,
    cover := a.separate.getD a.h.cover}

def paidD (a : Input) (b : Line) := History.fromDebtor (other a b)

def locate (a : Input) (k : Key) : Option Line :=
  match a.separate with
  | none => History.select a.h k
  | some _ =>
    if k = a.h.main.source.debt.key then some a.h.main else
      a.h.second.filter fun b => b.source.debt.key == k

theorem locate_iff (a k b) : locate a k = some b ↔
    (k = a.h.main.source.debt.key ∧ b = a.h.main) ∨
    (k ≠ a.h.main.source.debt.key ∧ a.h.second = some b ∧ b.source.debt.key = k ∧
      (a.separate = none → a.h.cover.guaranty.scope = .allExistingAndFuture ∧
        b.source.debt ∈ a.h.cover.catalogue ∧ a.h.main.source.debt ∈ a.h.cover.catalogue ∧
        EventKeys.Unique (a.h.cover.catalogue.map Bond.key))) := by
  cases d : a.separate with
  | none => simp [locate,d,History.select_iff]
  | some c =>
    by_cases m : k = a.h.main.source.debt.key
    · simp [locate,d,m,eq_comm]
    cases s : a.h.second with
    | none => simp [locate,d,s,m,Option.filter]
    | some l =>
      by_cases p : l = b
      · subst l; simp [locate,d,s,m,Option.filter]
      simp [locate,d,s,m,Option.filter,p]



def applied (a : Input) (u : Amounts) (b : Line) : Cover :=
  match a.separate with
  | none => History.adjusted a.h u
  | some c =>
    if b.source.debt.key = a.h.main.source.debt.key then {a.h.cover with spent := u.here}
    else {c with spent := u.other}

def balanceAt (a : Input) (u : Amounts) (b : Line) : DebtBalance :=
  if b.source.debt.key = a.h.main.source.debt.key then History.balanceAt a.h b u
  else Receipts.remaining b.source a.h.currency (paidD a b + u.other)

theorem due_main (a u) :
    (balanceAt a u a.h.main).due =
      a.h.main.source.debt.units - (History.fromDebtor a.h + u.here) := by
  simp [balanceAt,History.balanceAt,Receipts.remaining]

theorem due_second (a u b) (ne : b.source.debt.key ≠ a.h.main.source.debt.key) :
    (balanceAt a u b).due = b.source.debt.units - (paidD a b + u.other) := by
  simp [balanceAt,ne,Receipts.remaining]

theorem noOtherDirect (h u b) :
    balanceAt ⟨h,[],none⟩ u b = History.balanceAt h b u := by
  by_cases ne : b.source.debt.key = h.main.source.debt.key
  · simp [balanceAt,ne]
  simp [balanceAt,ne,History.balanceAt,paidD,other,History.fromDebtor,History.earlier,
    Residual.prior,volume]

def issue (a : Input) (u : Amounts) (doc : Key × Item Delivery) : Option Cession.Receipt := do
  guard (doc.2.time.through a.h.cut)
  let b ← locate a doc.1
  let x := balanceAt a u b
  let (_,z) ← Single.process (applied a u b) x b.terms a.h.start doc.2.time doc.2
  return Single.record x doc.2 z.successor.units

theorem issue_iff (a u doc j) : issue a u doc = some j ↔
    doc.2.time.through a.h.cut = true ∧
    ∃ b w z, locate a doc.1 = some b ∧
      Single.process (applied a u b) (balanceAt a u b) b.terms a.h.start
        doc.2.time doc.2 = some (w,z) ∧
      j = Single.record (balanceAt a u b) doc.2 z.successor.units := by
  cases t : doc.2.time.through a.h.cut <;>
    simp [issue,guard,t,Option.bind_eq_some]
  constructor
  · rintro ⟨b,s,⟨w,z⟩,r,rfl⟩
    exact ⟨b,s,w,z,r,rfl⟩
  rintro ⟨b,s,w,z,r,rfl⟩
  exact ⟨b,s,(w,z),r,rfl⟩

theorem original (a u doc j) (ok : issue a u doc = some j) :
    History.original j = doc := by
  obtain ⟨_,b,w,z,s,_,rfl⟩ := (issue_iff ..).mp ok
  have key : b.source.debt.key = doc.1 := by
    rcases (locate_iff ..).mp s with ⟨k,rfl⟩ | h
    · exact k.symm
    exact h.2.2.1
  have eq : (balanceAt a u b).principal.key = doc.1 := by
    unfold balanceAt
    split <;> exact key
  exact Prod.ext eq (Single.faithful _ _ _).1



def rebuild (a : Input) (u : Amounts) :
    List (Key × Item Delivery) → Option (List Cession.Receipt)
  | [] => some []
  | d :: ds => do
    let j ← issue a u d
    let rest ← rebuild a (u.add a.h.main.source.debt.key j) ds
    return j :: rest

def advance (a : Input) (u : Amounts) (xs : List Cession.Receipt) :=
  xs.foldl (fun v j => v.add a.h.main.source.debt.key j) u

def AllSteps (a : Input) (u : Amounts) (js : List Cession.Receipt) :=
  ∀ xs j ys, js = xs ++ j :: ys →
    issue a (advance a u xs) (History.original j) = some j

theorem steps_cons (a u j js) :
    AllSteps a u (j :: js) ↔ issue a u (History.original j) = some j ∧
    AllSteps a (u.add a.h.main.source.debt.key j) js := by
  constructor
  · intro s
    exact ⟨s [] j js rfl,fun xs r ys e => s (j :: xs) r ys (by rw [e]; rfl)⟩
  rintro ⟨p,q⟩ (_ | ⟨d,ds⟩) r ys e
  · cases e; exact p
  cases List.cons.inj e |>.1
  exact q ds r ys (List.cons.inj e).2

theorem empty_steps (a u) : AllSteps a u [] := by
  intro xs j ys e
  cases xs <;> cases e



theorem unprompted (a : Input) (u ds) (js : List Cession.Receipt) (n m : Nat) :
    let changed : Input := {a with
      h := {a.h with entries := js, cover := {a.h.cover with spent := n}},
      separate := a.separate.map (fun c => {c with spent := m})}
    rebuild changed u ds = rebuild a u ds := by
  intro changed
  have same (v d) : issue changed v d = issue a v d := by
    dsimp only [changed]
    cases a with
    | mk h ys s => cases s <;> rfl
  induction ds generalizing u with
  | nil => rfl
  | cons d ds ih =>
    rw [rebuild,rebuild,same]
    simp only [ih]

theorem rebuild_iff (a u ds js) : rebuild a u ds = some js ↔
    js.map History.original = ds ∧ AllSteps a u js := by
  induction ds generalizing u js with
  | nil => cases js <;> simp [rebuild,empty_steps]
  | cons d ds ih =>
    cases js with
    | nil => simp [rebuild,Option.bind_eq_some]
    | cons j js =>
      have pair : rebuild a u (d :: ds) = some (j :: js) ↔
          issue a u d = some j ∧ rebuild a (u.add a.h.main.source.debt.key j) ds = some js := by
        simp [rebuild,Option.bind_eq_some]
      rw [pair,ih,steps_cons,List.map_cons,List.cons.injEq]
      constructor
      · rintro ⟨p,m,q⟩
        have e := original _ _ _ _ p
        exact ⟨⟨e,m⟩,by rw [e]; exact p,q⟩
      rintro ⟨⟨rfl,m⟩,p,q⟩
      exact ⟨p,m,q⟩

theorem oldSteps (h u js) :
    AllSteps ⟨h,[],none⟩ u js ↔ History.Chain h u js := by
  induction js generalizing u with
  | nil => exact ⟨fun _ => .nil _, fun _ => empty_steps _ _⟩
  | cons j js ih =>
    have same : issue ⟨h,[],none⟩ u (History.original j) = some j ↔
        History.Posting h u j := by
      simp only [issue_iff,noOtherDirect,History.original,Single.original,History.Posting,
        locate,applied]
    rw [steps_cons,same,ih]
    exact ⟨fun ⟨p,q⟩ => .step p q, fun v => by cases v; exact ⟨by assumption,by assumption⟩⟩



def Posting (a : Input) (u : Amounts) (j : Cession.Receipt) :=
  let e := Single.original j
  let s := a.h.start
  e.time.through a.h.cut = true ∧
  ∃ b r, locate a j.delivery.what.forKey = some b ∧
    let c := applied a u b
    let x := balanceAt a u b
    let m := amount (prepare c x s) x.due
    Within c x s ∧ 0 < m ∧
    r = (⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,
           b.source.debt.key,.money a.h.currency,m⟩ : Suit) ∧
    History.Proper c x b.terms s e.time e r ∧
    j = Single.record x e (min r.qty e.what.units)

theorem posting_iff (a u j) :
    issue a u (History.original j) = some j ↔ Posting a u j := by
  have key (b) : (balanceAt a u b).file = b.source ∧
      (balanceAt a u b).currency = a.h.currency := by
    unfold balanceAt
    split <;> exact ⟨rfl,rfl⟩
  rw [issue_iff]
  constructor
  · rintro ⟨t,b,w,z,s,p,g⟩
    obtain ⟨r,q,v,eq⟩ := (History.document_iff ..).mp p
    obtain ⟨x,y,id⟩ := (recover_iff ..).mp q
    rw [(key b).1,(key b).2] at id
    exact ⟨t,b,r,s,x,y,id,v,by rw [← Prod.mk.inj eq |>.2] at g; exact g⟩
  rintro ⟨t,b,r,s,x,y,id,v,g⟩
  have p : recover (applied a u b) (balanceAt a u b) a.h.start = some r := by
    rw [recover_iff,(key b).1,(key b).2]
    exact ⟨x,y,id⟩
  exact ⟨t,b,_,_,s,History.sufficient _ _ _ _ _ _ _ p v,g⟩

def Verified (a : Input) :=
  ∀ xs j ys, a.h.entries = xs ++ j :: ys →
    Posting a (History.tally a.h.main.source.debt.key xs) j

theorem verified_iff (a) :
    rebuild a ⟨0,0⟩ a.h.book = some a.h.entries ↔
      a.h.entries.map History.original = a.h.book ∧ Verified a := by
  rw [rebuild_iff]
  simp only [Verified,AllSteps,posting_iff]
  rfl

theorem previous (a xs j ys) (ok : Verified a) (atStep : a.h.entries = xs ++ j :: ys) :
    let u := History.tally a.h.main.source.debt.key xs
    let e := Single.original j
    History.original j = (j.delivery.what.forKey,e) ∧ e.time.through a.h.cut = true ∧
    ∃ b w z, locate a j.delivery.what.forKey = some b ∧
      let c := applied a u b
      let x := balanceAt a u b
      Single.process c x b.terms a.h.start e.time e = some (w,z) ∧
      j.basis = c.guaranty.id ∧ e.what.giver = c.guaranty.surety ∧
      e.what.recipient = b.source.debt.creditor ∧
      z.successor = {b.source.debt with creditor := c.guaranty.surety, units := j.attributed} ∧
      z.date = e.time ∧ z.terms = b.terms ∧
      j.attributed = min (amount (prepare c x a.h.start) x.due) e.what.units ∧
      j.attributed + w.excessP = e.what.units ∧ j.attributed + z.held = x.due ∧
      Law (Single.fund c x b.terms e w) e.time := by
  let u := History.tally a.h.main.source.debt.key xs
  obtain ⟨t,b,w,z,s,p,g⟩ := (issue_iff ..).mp ((posting_iff ..).mpr (ok xs j ys atStep))
  have q : j.attributed = z.successor.units := congrArg Cession.Receipt.attributed g
  obtain ⟨key,_,giver,toK,_,sum,_,rest,_⟩ := Single.credited _ _ _ _ _ _ _ _ p
  obtain ⟨id,terms,date,_⟩ := Single.identity _ _ _ _ _ _ _ _ p
  have debt : (balanceAt a u b).principal = b.source.debt := by
    unfold balanceAt
    split <;> rfl
  rw [debt] at toK id
  have law := ((title ..).mp ((Transfer.together ..).mpr ((Single.trace ..).mp p).2.2)).1
  refine ⟨rfl,t,b,w,z,s,p,key,giver,toK,?_,date,terms,?_,?_,?_,law⟩
  · rw [q]; exact id
  · rw [q]; exact Single.proceeds _ _ _ _ _ _ _ _ p
  · rw [q]; exact sum
  rw [q,Nat.add_comm]; exact rest

end Dogma.Personal.Transfer.Heirs.HeirPortion
