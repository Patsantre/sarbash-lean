import Dogma.PactDeadlineBridge




set_option autoImplicit false
namespace Dogma.PactDeadline
open Cession Cession.Votes Cession.Votes.PactQuorum
open Plural.Active




def layout (d : Dossier) : Dossier :=
  {d with xs := d.xs.filter (· != d.x.move.next)}

def current (d : Dossier) := afterFile (layout d)

def Moved (d : Dossier) (r : Plan) (t : Moment) :=
  2 ≤ (layout d).xs.length ∧
  PartnerPact.Full d.x.right d.x.move (bargain d.x d.marks) ∧ Admitted d r t

def transfer (d : Dossier) (r : Plan) (t : Moment) : Option FileAt :=
  if 2 ≤ (layout d).xs.length then
    PartnerPact.project d.x.right d.x.move (bargain d.x d.marks) (layout d).xs
      (decide (evaluate d r t = .decided true))
  else none

theorem transfer_iff (d r t f) :
    transfer d r t = some f ↔ Moved d r t ∧ f = current d := by
  unfold transfer
  split
  · next many =>
    rw [PartnerPact.project_iff,decide_eq_true_eq,passed]
    simp only [Moved,many,true_and,and_assoc]
    rfl
  · next few => simp [Moved,few]

private theorem unchanged {d : Dossier} (out : d.x.move.next ∉ d.xs) : layout d = d := by
  have same (xs : List Person) (h : d.x.move.next ∉ xs) :
      xs.filter (· != d.x.move.next) = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.mem_cons,not_or] at h
      simp [List.filter_cons,Ne.symm h.1,ih h.2]
  simp [layout,same d.xs out]

theorem previousTransfer (d : Dossier) (a t) (out : d.x.move.next ∉ d.xs) :
    transfer d (plain a) t = Coalitions.transfer d a t := by
  have same : Admitted d (plain a) t ↔ Coalitions.Admitted d a t := by
    rw [← passed,previous d a t out,← Coalitions.passed]
    cases Coalitions.evaluate d a t <;> simp [liftVerdict]
  have many (h : Coalitions.Admitted d a t) : 2 ≤ d.xs.length := by
    obtain ⟨⟨⟨c,i⟩,ok⟩,_⟩ := h
    exact (ok c i).1.2.2.2.1
  have eq (f) : transfer d (plain a) t = some f ↔ Coalitions.transfer d a t = some f := by
    rw [transfer_iff,Coalitions.transfer_iff,Moved,Coalitions.Moved,same,current,unchanged out]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨many h.1.2,h.1⟩,h.2⟩⟩
  cases e : Coalitions.transfer d a t with
  | some f => exact (eq f).mpr e
  | none =>
    cases z : transfer d (plain a) t with
    | none => rfl
    | some f => exact False.elim (by have k := (eq f).mp z; rw [e] at k; cases k)

theorem singleFile {d r t f} (h : transfer d r t = some f) {s y}
    (k : transfer d s t = some y) : f = y :=
  ((transfer_iff ..).mp h).2.trans ((transfer_iff ..).mp k).2.symm

theorem layoutHolder (d p) : Holder (layout d) p ↔ Holder d p := by
  by_cases h : p = d.x.move.next <;> simp [layout,Holder,h,List.mem_filter]

theorem holders_iff (d p) : p ∈ (current d).debt.file.group.holders.ids ↔ Holder d p :=
  (holders ..).trans (layoutHolder d p)

theorem internal_iff {d r t f} (h : transfer d r t = some f)
    (i : d.x.move.next ∈ d.xs) (p) :
    p ∈ f.debt.file.group.holders.ids ↔ p ∈ d.xs ∧ p ≠ d.x.move.old := by
  obtain ⟨m,rfl⟩ := (transfer_iff ..).mp h
  rw [holders_iff,Holder]
  exact or_iff_right_of_imp (fun e => e.symm ▸ And.intro i (Ne.symm m.2.2.1.1.1.2.2.2))

private theorem shape {d r t} (m : Moved d r t) :
    PartnerPact.Creditors d.x.move (layout d).xs := by
  obtain ⟨⟨dist,old,_,diff⟩,noPay⟩ := m.2.2.1.1
  exact ⟨filtered dist _,List.mem_filter.mpr ⟨old,(bne_iff_ne ..).mpr diff⟩,
    by simp [layout,List.mem_filter],m.1,fun i => noPay (List.mem_filter.mp i).1⟩

theorem distinct {d r t f} (h : transfer d r t = some f) :
    Many.Distinct f.debt.file.group.holders.ids := by
  obtain ⟨m,rfl⟩ := (transfer_iff ..).mp h
  obtain ⟨dist,_,fresh,_⟩ := shape m
  exact .cons (fun i => fresh (List.mem_filter.mp i).1) (filtered dist (· != d.x.move.old))





private theorem forBalance {d r t} (m : Moved d r t) :
    ∃ c, PactQuorum.Moved (layout d) c t := by
  let q : Quota := {}
  let c : Clause := ⟨d.x,d.x.move.date,true,q⟩
  have active : Live (layout d).x c := ⟨rfl,rfl,by simp [layout,c,Moment.through]⟩
  have legal : LegalList (others d.x.move (layout d).xs) q :=
    (wellFormed_iff ..).mp (by simp [wellFormed,eligible,q,Many.distinct])
  refine ⟨some c,m.2.1,⟨shape m,?_⟩,m.2.2.2.2.1,.inl ⟨c,rfl,active,?_⟩⟩
  · rintro w e _
    cases e
    exact legal
  · simp [c,q,PactQuorum.Support,zero]

theorem ceiling_iff {d r t} (m : Moved d r t) (p) :
    Plural.Active.ceiling (current d).debt (debtor (current d)) p =
      some d.x.right.b.units ↔ Holder d p := by
  obtain ⟨_,ok⟩ := forBalance m
  exact (PactQuorum.ceiling_iff ok p).trans (layoutHolder d p)

def consult {α : Type} (d : Dossier) (r : Plan) (q : Tape) (t : Moment)
    (query : FileAt → Option α) := do
  let f ← transfer d r t
  guard (Outsider.clearTape d.x.move q t)
  query f

theorem consult_iff {α : Type} (d r q t) (query : FileAt → Option α) (z) :
    consult d r q t query = some z ↔ Moved d r t ∧
    Outsider.clearTape d.x.move q t = true ∧ query (current d) = some z := by
  unfold consult
  simp only [bind,Option.bind_eq_some,transfer_iff]
  cases h : Outsider.clearTape d.x.move q t <;> simp [guard,h,and_assoc]

def book (d : Dossier) (r : Plan) (u : Plural.Active.Effect) (v : Priority)
    (q : Tape) (t : Moment) :=
  consult d r q t (fun f => Plural.Active.evaluate u v f q t)

def view (d : Dossier) (r : Plan) (u : Plural.Active.Effect) (v : Priority)
    (q : Tape) (t : Moment) (p : Person) :=
  consult d r q t (fun f => Balance.check u v f q t p)

theorem book_iff (d r u v q t z) :
    book d r u v q t = some z ↔
      let f := current d
      let events := Plural.Active.scope f q t
      Moved d r t ∧ Outsider.clearTape d.x.move q t = true ∧
      Plural.Active.Coherent f events ∧
      Plural.Active.Moves u v f events.demands (Plural.Active.start f) events.handovers z := by
  simp only [book,consult_iff,Plural.Active.evaluate_iff]

theorem conserved {d r u v q t z} (h : book d r u v q t = some z) :
    z.due + Plural.sum z.credits = d.x.right.b.units :=
  (Plural.Active.conserved ((book_iff ..).mp h).2.2.2).1

theorem view_iff (d r u v q t p y) : view d r u v q t p = some y ↔
    Holder d p ∧ ∃ z, book d r u v q t = some z ∧
      Balance.response (current d) v q t p z.due = y := by
  simp only [view,consult_iff,Balance.result,holders_iff,book_iff]
  constructor
  · rintro ⟨m,c,i,z,k,w,e⟩
    exact ⟨i,z,⟨m,c,k,w⟩,e⟩
  · rintro ⟨i,z,⟨m,c,k,w⟩,e⟩
    exact ⟨m,c,i,z,k,w,e⟩

theorem closed_iff (d r u v q t p) : view d r u v q t p = some .closed ↔
    Holder d p ∧ ∃ z, book d r u v q t = some z ∧ Plural.sum z.credits = d.x.right.b.units := by
  simp only [view,consult_iff,Balance.closed_iff,holders_iff]
  constructor
  · rintro ⟨m,c,i,z,k,e⟩
    have h : book d r u v q t = some z := (consult_iff ..).mpr ⟨m,c,k⟩
    exact ⟨i,z,h,by simpa [e] using conserved h⟩
  · rintro ⟨i,z,h,e⟩
    have total := conserved h
    obtain ⟨m,c,k⟩ := (consult_iff ..).mp h
    exact ⟨m,c,i,z,k,by omega⟩

theorem allClosed {d r u v q t p} (h : view d r u v q t p = some .closed) (k) :
    view d r u v q t k = some .closed ↔ Holder d k := by
  rw [closed_iff,and_iff_left ((closed_iff ..).mp h).2]



theorem receipt_iff (d r u v t l w z) (h : Presented (layout d) l w t) :
    book d r u v ⟨[l],[w]⟩ t = some z ↔ Moved d r t ∧
      z = ⟨d.x.right.b.units - w.what.units,
        [(l.what.creditor,min d.x.right.b.units w.what.units)],w.what.units - d.x.right.b.units⟩ := by
  rw [book,consult_iff]
  by_cases m : Moved d r t
  · obtain ⟨_,k⟩ := forBalance m
    obtain ⟨c,b,_⟩ := PactQuorum.receipt k h u v
    have eq : (layout d).x = d.x := rfl
    rw [eq] at c b
    simp only [current,m,c,b,true_and,Option.some.injEq]
    exact eq_comm
  · simp [m]

theorem payment_iff (d r u v t l w p y) (h : Presented (layout d) l w t) :
    view d r u v ⟨[l],[w]⟩ t p = some y ↔ Moved d r t ∧ Holder d p ∧
      y = (if d.x.right.b.units ≤ w.what.units then .closed else
        .ready (d.x.right.b.units - w.what.units) (l.what.creditor == p)
          (.only l.what.creditor)) := by
  by_cases m : Moved d r t
  · obtain ⟨c,k⟩ := forBalance m
    rw [view,consult_iff]
    have base := PactQuorum.payment_iff (layout d) c u v t l w p y h
    rw [PactQuorum.view_check,layoutHolder] at base
    simpa only [m,k,true_and,current] using base
  · simp [view,consult_iff,m]

end Dogma.PactDeadline
