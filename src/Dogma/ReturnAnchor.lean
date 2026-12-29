import Dogma.ReturnLog
import Dogma.ReturnAssetScope





set_option autoImplicit false
namespace Dogma.ReturnAnchor
open One.History One.History.ReturnLog One.History.RestoredAll

structure File where
  book : Ledger
  right : Key
  currency : Key

  document : Key → Option Key

def inScope (f : File) (r : Row) :=
  r.act.deal == f.book.first.deal && f.document r.act.uid == some f.book.first.source

def localBook (f : File) : Ledger :=
  { f.book with rows := f.book.rows.filter (inScope f) }

theorem visible_iff (f : File) (r : Row) :
    r ∈ seen (localBook f) ↔ r ∈ seen f.book ∧ r.act.deal = f.book.first.deal ∧
      f.document r.act.uid = some f.book.first.source := by
  simp [seen,localBook,inScope,List.mem_filter,and_assoc,and_left_comm,and_comm]



def rights (f : File) :=
  (goods (file (localBook f))).filter fun x => x.what.object == .right f.right

def check (f : File) : Bool :=
  let a := f.book.first
  let b := f.book.second
  let es := items (localBook f) .original
  Trace.ordered ((seen f.book).map Row.act) &&
  (seen f.book).all (fun r => r.act.deal != a.deal || (f.document r.act.uid).isSome) &&
  a.source == b.source && a.basis == .agreement && b.basis == .agreement &&
  a.conduct == .doAct && b.conduct == .doAct &&
  a.object == .right f.right && b.object == .money f.currency &&
  decide (0 < a.units ∧ 0 < b.units ∧ volume a f.book.cut es ≤ a.units ∧
    volume b f.book.cut es ≤ b.units ∧ (rights f).length ≤ 1)

def Exchange (f : File) : Prop :=
  let a := f.book.first
  let b := f.book.second
  let es := items (localBook f) .original
  Trace.Admissible ((seen f.book).map Row.act) ∧
  (∀ r ∈ seen f.book, r.act.deal = a.deal → (f.document r.act.uid).isSome = true) ∧
  a.source = b.source ∧ a.basis = .agreement ∧ b.basis = .agreement ∧
  a.conduct = .doAct ∧ b.conduct = .doAct ∧
  a.object = .right f.right ∧ b.object = .money f.currency ∧
  0 < a.units ∧ 0 < b.units ∧ volume a f.book.cut es ≤ a.units ∧
  volume b f.book.cut es ≤ b.units ∧ (rights f).length ≤ 1

theorem check_iff (f : File) : check f = true ↔ Exchange f := by
  have imp (x y : Deal) (p : Prop) : (¬ x = y ∨ p) ↔ (x = y → p) := by
    by_cases h : x = y <;> simp [h]
  simp [check,Exchange,Trace.ordered_iff,List.all_eq_true,imp,and_assoc]



def entries (f : File) : Option (List (Bond × Account)) :=
  if check f then
    (statement (localBook f)).map fun xs => xs.filter fun q => q.1.object == .right f.right
  else none

def Listed (f : File) (b : Bond) (a : Account) : Prop :=
  ∃ xs, entries f = some xs ∧ (b,a) ∈ xs

theorem listed_iff (f b a) : Listed f b a ↔
    Exchange f ∧ Entry (localBook f) b a ∧ b.object = .right f.right := by
  unfold Listed entries Entry
  rw [← check_iff]
  cases check f <;> cases statement (localBook f) <;> simp [List.mem_filter]

private theorem transfer_iff (f : File) (x : Item Delivery) (e : Exchange f)
    (h : Admissible (localBook f)) (g : Given (file (localBook f)) x) :
    x.what.object = .right f.right ↔ Qualifies f.book.first x := by
  obtain ⟨_,_,_,_,_,_,_,obj,money,_⟩ := e
  obtain ⟨r,m,t,p,rfl⟩ := (member _ .original _).mp g.1
  have d := h.2.2.2.2.2.2.2.1 r (List.mem_filter.mpr ⟨m,t⟩)
  rw [Directed,p] at d
  change Qualifies f.book.first r.act ∨ Qualifies f.book.second r.act at d
  constructor
  · intro eq
    rcases d with q|q
    · exact q
    · have bad := q.2.2.1.2.2.2.1
      rw [money,eq] at bad
      contradiction
  · exact fun q => q.2.2.1.2.2.2.1.symm.trans obj



def Owed (f : File) (b : Bond) (a : Account) : Prop :=
  let l := localBook f
  Exchange f ∧ Admissible l ∧
  ∃ x, Given (file l) x ∧ Qualifies f.book.first x ∧ b = Gain.restore x ∧
    ∃ n, Received b f.book.cut (items l .repayment) n ∧ Balances b.units n a

theorem owed_iff (f b a) : Listed f b a ↔ Owed f b a := by
  rw [listed_iff,entry_iff]
  constructor
  · rintro ⟨e,⟨ok,x,g,rfl,v⟩,obj⟩
    exact ⟨e,ok,x,g,(transfer_iff _ _ e ok g).mp obj,rfl,v⟩
  · rintro ⟨e,ok,x,g,q,rfl,v⟩
    exact ⟨e,⟨ok,x,g,rfl,v⟩,(transfer_iff _ _ e ok g).mpr q⟩

theorem original (f b a) (h : Listed f b a) :
    (∃ bs, initial (file (localBook f)) = some bs ∧ b ∈ bs) ∧
    f.document b.source = some f.book.first.source ∧
    b.key = b.source ∧ b.deal = f.book.first.deal ∧ b.basis = .restitution ∧
    b.debtor = f.book.second.debtor ∧ b.creditor = f.book.second.creditor ∧
    b.object = .right f.right ∧ a.credited + a.openAmount = b.units ∧ a.extra = 0 := by
  obtain ⟨_,en,obj⟩ := (listed_iff ..).mp h
  obtain ⟨z,bal,_⟩ := residue _ _ _ en
  obtain ⟨r,m,_,src,_⟩ := ReturnLog.source _ _ _ en
  have doc := (visible_iff ..).mp m |>.2.2
  rw [src] at doc
  obtain ⟨_,ok,x,g,q,rfl,_⟩ := (owed_iff ..).mp h
  have roles := q.2.2.1
  refine ⟨(restore_iff ..).mpr ⟨ok.2.2.2.2.2.1,x,g,rfl⟩,doc,rfl,q.1,rfl,
    roles.2.1.symm.trans ok.2.2.2.1,roles.1.symm.trans ok.2.2.1,obj,bal,z⟩

theorem repayment_iff (f : File) (x : Item Delivery) :
    x ∈ items (localBook f) .repayment ↔
    x ∈ items f.book .repayment ∧ x.deal = f.book.first.deal ∧
      f.document x.uid = some f.book.first.source := by
  rw [member,member]
  constructor
  · rintro ⟨r,m,t,p,rfl⟩
    obtain ⟨s,d,w⟩ := (visible_iff f r).mp (List.mem_filter.mpr ⟨m,t⟩)
    exact ⟨⟨r,(List.mem_filter.mp s).1,t,p,rfl⟩,d,w⟩
  · rintro ⟨⟨r,m,t,p,rfl⟩,d,w⟩
    have s := (visible_iff f r).mpr ⟨List.mem_filter.mpr ⟨m,t⟩,d,w⟩
    exact ⟨r,(List.mem_filter.mp s).1,t,p,rfl⟩

theorem unique (f b a c d) (h : Listed f b a) (k : Listed f c d) :
    b = c ∧ a = d := by
  obtain ⟨e,l,x,g,q,rfl,v⟩ := (owed_iff ..).mp h
  obtain ⟨_,_,y,j,u,rfl,w⟩ := (owed_iff ..).mp k
  have mx : x ∈ rights f := List.mem_filter.mpr
    ⟨(given_iff ..).mpr g,(beq_iff_eq ..).mpr ((transfer_iff _ _ e l g).mpr q)⟩
  have my : y ∈ rights f := List.mem_filter.mpr
    ⟨(given_iff ..).mpr j,(beq_iff_eq ..).mpr ((transfer_iff _ _ e l j).mpr u)⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,bound⟩ := e
  have same : x = y := by
    generalize rights f = xs at mx my bound
    match xs with
    | [] => contradiction
    | [_] => simp at mx my; exact mx.trans my.symm
    | _::_::_ => simp at bound
  subst y
  exact ⟨rfl, ((balance_iff ..).mpr v).symm.trans ((balance_iff ..).mpr w)⟩

end Dogma.ReturnAnchor
