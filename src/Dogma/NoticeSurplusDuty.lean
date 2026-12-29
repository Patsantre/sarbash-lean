import Dogma.NoticeSurplus


set_option autoImplicit false
namespace Dogma.Personal.Alert.Arrangement.Source.Surplus
open Secondary.Warning (Proper)
open Transfer.SuretyOutcome
open Secondary.Triangle (Money)



def Served (w : Basis) (f : File) :=
  (w = .claim ∧ ∃ e ∈ f.letters, Proper f.p e f.p.callId f.p.called f.stop) ∨
  ∃ k u, f.p.suit = some (k,u) ∧
    ∃ e, (e ∈ f.letters ∨ e ∈ f.joined) ∧ Proper f.p e k u f.stop

theorem activeSuit (f : File) (k u) :
    (atPayment f).p.suit = some (k,u) ↔ f.p.suit = some (k,u) ∧ u.earlier f.stop = true := by
  cases s : f.p.suit with
  | none => simp [atPayment,s]
  | some a =>
    obtain ⟨j,t⟩ := a
    cases h : t.earlier f.stop <;> simp [atPayment,s,Option.bind,h]
    all_goals rintro rfl rfl; simp [h]

theorem service (w f) :
    notice w (atPayment f).p f.stop f.letters f.joined = true ↔ Served w f := by
  rw [notice_iff]
  constructor
  · rintro (a | ⟨k,u,g,_,e,m,p⟩ | ⟨k,u,g,e,m,p⟩)
    · exact .inl a
    · exact .inr ⟨k,u,((activeSuit ..).mp g).1,e,.inl m,p⟩
    · exact .inr ⟨k,u,((activeSuit ..).mp g).1,e,.inr m,p⟩
  · rintro (a | ⟨k,u,g,e,m,p⟩)
    · exact .inl a
    have earlier := Moment.trans p.2.2.2.2.1 p.2.2.2.2.2
    have suit := (activeSuit ..).mpr ⟨g,earlier⟩
    rcases m with l | j
    · exact .inr (.inl ⟨k,u,suit,earlier,e,l,p⟩)
    · exact .inr (.inr ⟨k,u,suit,e,j,p⟩)

theorem absent (f : File) : Omission.Absent f ↔ ¬ Served .claim f := by
  constructor
  · intro a h
    exact Bool.false_ne_true ((Omission.silent f a .claim).symm.trans ((service ..).mpr h))
  · intro h
    refine ⟨fun p => h (.inl ⟨rfl,p⟩),?_,?_⟩
    · rintro ⟨k,u,g,e,m,p⟩
      exact h (.inr ⟨k,u,((activeSuit ..).mp g).1,e,.inl m,p⟩)
    · rintro ⟨k,u,g,e,m,p⟩
      exact h (.inr ⟨k,u,((activeSuit ..).mp g).1,e,.inr m,p⟩)

theorem notified {c birth ps ok f w v b} (h : ask c birth ps ok f w v = some b) :
    b.canInform = true ∧
    (b.canJoin = true ↔ ∃ i u, f.p.suit = some (i,u) ∧
      f.p.called.through u = true ∧ u.earlier f.stop = true) ∧
    (b.notified = true ↔ Served w f) := by
  obtain ⟨a,rfl⟩ := (ask_iff ..).mp h
  exact ⟨a.called,(Information.possible ..).2,service w f⟩



def Available (f : File) (d : Defect) :=
  d ∈ f.issues ∧ d.available.earlier f.stop = true

def Reply (f : File) (start : Moment) (id : Key) (xs : List Sent) :=
  ∃ e ∈ xs, e.sender = f.p.obligation.debt.debtor ∧ e.target = f.p.obligation.additional ∧
    ((e.matter = f.p.callId ∧ f.p.called.earlier e.received = true) ∨
      ∃ u, f.p.suit = some (e.matter,u) ∧ f.p.called.through u = true ∧
        u.earlier e.received = true) ∧
    e.id = id ∧ start.through e.received = true ∧ e.received.earlier f.stop = true

theorem replied (f t k xs) :
    returned (atPayment f) t k xs = true ↔ Reply f t k xs := by
  rw [returned_iff]
  simp only [sameMatter_iff,activeSuit]
  constructor
  · rintro ⟨e,m,s,a,p,i,l,r⟩
    refine ⟨e,m,s,a,?_,i,l,r⟩
    exact p.imp_right (fun ⟨u,g,b,h⟩ => ⟨u,g.1,b,h⟩)
  · rintro ⟨e,m,s,a,p,i,l,r⟩
    refine ⟨e,m,s,a,?_,i,l,r⟩
    exact p.imp_right (fun ⟨u,g,b,h⟩ => ⟨u,⟨g,Moment.trans h r⟩,b,h⟩)

theorem required (w f d) :
    due w (atPayment f) d = true ↔ Served w f ∧ Available f d := by
  simp only [due,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  exact and_congr (service ..) Iff.rfl

theorem duty {c birth ps ok f w v b} (h : ask c birth ps ok f w v = some b) (d) :
    d ∈ b.instruction.mustTell ↔ Served w f ∧ Available f d := by
  rw [((ask_iff ..).mp h).2]
  change d ∈ needs w (atPayment f) ↔ _
  rw [needs,List.mem_filter,required]
  exact ⟨And.right,fun x => ⟨x.2.1,x⟩⟩

theorem duty_iff (c birth ps ok f w v d) :
    (∃ b, ask c birth ps ok f w v = some b ∧ d ∈ b.instruction.mustTell) ↔
      Facts c birth ps ok f ∧ Served w f ∧ Available f d := by
  constructor
  · rintro ⟨_,h,m⟩
    exact ⟨((ask_iff ..).mp h).1,(duty h d).mp m⟩
  · rintro ⟨a,s,m⟩
    have h := (ask_iff c birth ps ok f w v _).mpr ⟨a,rfl⟩
    exact ⟨_,h,(duty h d).mpr ⟨s,m⟩⟩

theorem omission {c birth ps ok f w v b} (h : ask c birth ps ok f w v = some b) (d) :
    d ∈ b.instruction.notTold ↔
      Served w f ∧ Available f d ∧ ¬ Reply f d.available d.id f.told := by
  have a := duty h d
  rw [((ask_iff ..).mp h).2] at a ⊢
  change d ∈ pending w (atPayment f) ↔ _
  change d ∈ needs w (atPayment f) ↔ _ at a
  simp only [pending,List.mem_filter,a,Bool.not_eq_true',and_assoc]
  rw [← replied, ← ne_eq, ← Bool.eq_false_iff]
  rfl

theorem documents {c birth ps ok f w v b} (h : ask c birth ps ok f w v = some b) (g) :
    g ∈ b.instruction.notSent ↔ ¬ Reply f g.available g.id f.sent ∧
      ((v = .byRequest ∧ Demand.owes w (atPayment f) g = true) ∨
       ((∃ r, v = .byDefect r) ∧ g ∈ f.proof ∧
        ∃ d ∈ b.instruction.mustTell, needed .objection (atPayment f) d g = true)) := by
  rw [((ask_iff ..).mp h).2, ← replied, ← ne_eq, ← Bool.eq_false_iff]
  exact evidence w v (atPayment f) g

theorem filterOnce {α : Type} (key : α → Key) {xs : List α}
    (u : EventKeys.Unique (xs.map key)) (p : α → Bool) :
    EventKeys.Unique ((xs.filter p).map key) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases u with
    | add ne tail =>
      simp only [List.filter_cons]
      split
      · refine .add ?_ (ih tail)
        intro m
        obtain ⟨a,aIn,h⟩ := List.mem_map.mp m
        exact ne (List.mem_map.mpr ⟨a,(List.mem_filter.mp aIn).1,h⟩)
      · exact ih tail

theorem once {c birth ps ok f w v b} (h : ask c birth ps ok f w v = some b) :
    EventKeys.Unique (b.instruction.mustTell.map Defect.id) ∧
    EventKeys.Unique (b.instruction.notTold.map Defect.id) ∧
    EventKeys.Unique (b.instruction.mustSend.map Paper.id) ∧
    EventKeys.Unique (b.instruction.notSent.map Paper.id) := by
  obtain ⟨a,rfl⟩ := (ask_iff ..).mp h
  simp only [brief,advice,report,pending,needs,sheets]
  refine ⟨filterOnce _ a.issues _,filterOnce _ (filterOnce _ a.issues _) _,
    filterOnce _ a.papers _,filterOnce _ (filterOnce _ a.papers _) _⟩

def resize (f : File) (n : Nat) := {f with p := {f.p with amount := n}}
def communication (b : Brief) := (b.canInform,b.canJoin,b.notified,b.instruction)



theorem sameDuty (c birth ps ok f w v n) (a : 0 < f.p.amount) (b : 0 < n) :
    (ask c birth ps ok (resize f n) w v).map communication =
    (ask c birth ps ok f w v).map communication := by
  have eq : accepts c birth ps ok (resize f n) = accepts c birth ps ok f := by
    simp [accepts,resize,a,b]
    <;> rfl
  rw [ask,ask,eq]
  split <;> rfl

end Dogma.Personal.Alert.Arrangement.Source.Surplus
