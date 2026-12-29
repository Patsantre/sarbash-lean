import Dogma.NoticeRevisionDecision



set_option autoImplicit false
namespace Dogma.Personal.Alert.NoticeRevision
open Arrangement Arrangement.Source
open Transfer.SuretyOutcome (Cover Joint)
open AfterPayment (reference)



theorem coherent {c a s r d p q u b y k}
    (i : prepare c a.birth a.previous a.complete s = some (p,b))
    (j : verdict c a s = some (q,y)) (l : contest c a s r d = some (u,k)) :
    p = q ∧ q = u ∧ b = y.initial ∧
      (k = true ↔ ¬ (d ∈ b.instruction.mustTell ∧ ¬ Saved p ∧
        Surplus.Gap s.view b.instruction d)) := by
  obtain ⟨⟨sel,_,_,_⟩,test⟩ := (contest_iff ..).mp l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (i.symm.trans (same_instruction j)))
  have eq := unique ((verdict_iff ..).mp j).1 sel
  subst u
  exact ⟨rfl,rfl,rfl,test.trans (not_congr (((protection j d).1.symm.trans
    (loss j d)).trans (and_congr_left fun _ => (duty (same_instruction j) d).symm)))⟩

def add (s : Input) (e : Edition) := {s with register := e :: s.register}



theorem unchanged (c a s e)
    (h : ¬ Visible (reference c s.file) s.file.stop e) :
    (∀ birth ps ok, prepare c birth ps ok (add s e) = prepare c birth ps ok s) ∧
    verdict c a (add s e) = verdict c a s ∧
    ∀ r d, contest c a (add s e) r d = contest c a s r d := by
  have eq : choice c (add s e) = choice c s := ignore h s.register
  have same : verdict c a (add s e) = verdict c a s := by
    unfold verdict applyOne
    rw [eq]
    rfl
  refine ⟨?_,same,?_⟩
  · intro birth ps ok
    unfold prepare applyOne
    rw [eq]
    rfl
  · intro r d
    unfold contest
    rw [same]
    rfl

theorem other_call (c a s e) (h : e.call ≠ s.file.p.callId) :
    verdict c a (add s e) = verdict c a s :=
  (unchanged c a s e fun v => h ((address_iff ..).mp v).2.2.2.1).2.1


theorem frozen {c a s p y} (h : verdict c a s = some (p,y))
    (e : Edition) (later : a.actual.time.through e.pact.agreed = true) :
    verdict c a (add s e) = some (p,y) ∧
    ∀ r d, contest c a (add s e) r d = contest c a s r d := by
  have invisible : ¬ Visible (reference c s.file) s.file.stop e := by
    rintro ⟨_,t⟩
    rw [(payment h).1] at t
    simp only [Moment.before_iff,Moment.through_iff] at t later
    omega
  obtain ⟨_,same,all⟩ := unchanged c a s e invisible
  exact ⟨same.trans h,all⟩



theorem same_terms {c a s t e f y z}
    (one : verdict c a s = some (some e,y)) (two : verdict c a t = some (some f,z))
    (file : s.file = t.file) (basis : s.basis = t.basis) (view : s.view = t.view)
    (exceptFor : e.pact.exceptFor = f.pact.exceptFor) (retain : e.pact.retain = f.pact.retain) :
    y = z := by
  obtain ⟨_,_,l,r⟩ := (verdict_iff ..).mp one
  obtain ⟨_,_,m,q⟩ := (verdict_iff ..).mp two
  have title := Option.some.inj (((OriginalReceipt.transfer_iff ..).mpr l.2.1).symm.trans
    ((OriginalReceipt.transfer_iff ..).mpr m.2.1))
  conv => lhs; rw [r]
  conv => rhs; rw [q]
  simp only [finish,update,answer,governed,Option.map,governing,file,basis,view,
    exceptFor,retain,title]



theorem retain_only {c a s t e f y z}
    (one : verdict c a s = some (some e,y)) (two : verdict c a t = some (some f,z))
    (file : s.file = t.file) (basis : s.basis = t.basis) (view : s.view = t.view)
    (exceptFor : e.pact.exceptFor = f.pact.exceptFor) (keep : f.pact.retain = true) :
    y.initial = z.initial ∧ z.lost = [] := by
  have left := listed_ask (same_instruction one)
  have right := listed_ask (same_instruction two)
  have u : listed s (some e) = listed t (some f) := by
    simp only [listed,governed,Option.map,governing,file,exceptFor]
  rw [u,basis,view] at left
  refine ⟨Option.some.inj (left.symm.trans right),?_⟩
  rw [congrArg Surplus.Review.lost ((verdict_iff ..).mp two).2.2.2]
  exact Arrangement.survive _ _ _ keep

theorem statement {c a s p y} (h : verdict c a s = some (p,y)) :
    Surplus.statement y = answer s p := by
  rw [((verdict_iff ..).mp h).2.2.2]
  rfl


theorem old_obliged (s : Input) (e : Edition) (d : Defect) :
    d ∈ (answer s (some e)).mustTell ↔
      due s.basis (atPayment s.file) d = true ∧ d.id ∉ e.pact.exceptFor :=
  Arrangement.obliged s.basis (atPayment s.file) e.pact d

theorem old_offer (b f p w v q r) :
    offer b f (some p) w v q = some r ↔
      (∃ base, offer b f none w v q = some base) ∧ Arrangement.addresses b f p = true ∧
      r = Arrangement.report w v (atPayment (governing f (some p))) := by
  simp only [issued,accepted,Option.all,Bool.and_eq_true,governing,
    exists_and_left,exists_eq',and_true]
  constructor
  · rintro ⟨⟨⟨⟨n,j⟩,k⟩,l⟩,g,z,e⟩
    exact ⟨⟨⟨⟨n,k⟩,l⟩,g,z⟩,j,e.symm⟩
  · rintro ⟨⟨⟨⟨n,k⟩,l⟩,g,z⟩,j,e⟩
    exact ⟨⟨⟨⟨n,j⟩,k⟩,l⟩,g,z,e.symm⟩

open VolumeCheck (Meaning asNominal)
open OriginalReceipt (record)



theorem old_joint (m : Meaning) (b) (s : Input) (e : Edition) (q r) :
    Arrangement.Joint.read m b s.file (some e.pact) s.basis s.view q = some r ↔
    (∃ base, Arrangement.Joint.read m b s.file none s.basis s.view q = some base) ∧
    Arrangement.addresses b s.file e.pact = true ∧ r = answer s (some e) := by
  simp only [Arrangement.Joint.cleared,old_offer,exists_and_left,and_assoc]
  rfl



theorem priorOnly {c a s e y} (h : verdict c a s = some (some e,y)) (m : Meaning) (r) :
    Arrangement.Joint.read m (record c a) s.file (some e.pact) s.basis s.view
      y.title.successor = some r ↔
    (∃ base, Arrangement.Joint.read m (record c a) s.file none s.basis s.view
      y.title.successor = some base) ∧
    e.pact.agreed.earlier s.file.p.called = true ∧ r = Surplus.statement y := by
  rw [old_joint,statement h]
  apply and_congr_right
  rintro ⟨base,g⟩
  obtain ⟨_,_,o⟩ := (Arrangement.Joint.cleared ..).mp g
  obtain ⟨_,_,⟨_,_,matchDebt⟩,_⟩ := (issued ..).mp o
  simp only [matchesDebt,Bool.and_eq_true,beq_iff_eq,and_assoc] at matchDebt
  have eq : s.file.p.obligation.debt = (record c a).payment.primary.b := matchDebt.1
  obtain ⟨sel,_,l,_⟩ := (verdict_iff ..).mp h
  obtain ⟨_,_,_,names,_,_,debt,_⟩ := l.1.names
  obtain ⟨bond,id,debtor,surety,_,_,ok⟩ := parties sel
  have who := ((Dogma.Personal.selected ..).mp names).1
  rw [Arrangement.agreement]
  have same := bond.trans (debt.symm.trans eq)
  change (_ ∧ e.pact.undertaking = c.i.id ∧ e.pact.debtor = c.i.debtor ∧
    e.pact.surety = c.i.surety ∧ _ ∧ _) ∧ _ ↔ _
  simp only [same,id,debtor,who,surety,ok,true_and,and_true]



theorem ordinary (c a s r d k) :
    contest c a s r d = some (none,k) ↔ Selected c s none ∧
    Portion.contest c a s.file s.filing s.basis s.view r d = some k := by
  rw [contest_iff,Scope,Portion.contest_iff,and_assoc,and_assoc,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro g
  have avail := g.2.2.2.2.2.2
  have eq : listed s none = s.file := by
    change {s.file with agreement := false} = s.file
    rw [← g.1.standard]
  simp [Barred,eq,Duty,avail,Exempt,Saved]






def release (paid : Moment) (q : Pick) :=
  q.any fun e => paid.earlier e.pact.agreed && e.pact.retain

def LaterTerm (paid : Moment) (q : Pick) :=
  ∃ e, q = some e ∧ paid.earlier e.pact.agreed = true ∧ e.pact.retain = true

theorem release_iff (paid q) : release paid q = true ↔ LaterTerm paid q := by
  cases q <;> simp [release,LaterTerm,Option.any]

def ifWaiver (c : Cover) (a : Joint) (s : Input) (r : Item Bond) (d : Defect) :
    Option (Pick × Bool × Pick × Bool) := do
  let (p,k) ← contest c a s r d
  let q ← select (reference c s.file) r.time s.register
  some (p,k,q,k || release a.actual.time q)

theorem waiver_iff (c a s r d p k q b) :
    ifWaiver c a s r d = some (p,k,q,b) ↔
      Scope c a s r d p ∧ (k = true ↔ ¬ Barred c s p d) ∧
      Chosen (reference c s.file) r.time s.register q ∧
      (b = true ↔ ¬ Barred c s p d ∨ LaterTerm a.actual.time q) := by
  simp only [ifWaiver,bind,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u,j⟩,h,t,g,rfl,rfl,rfl,rfl⟩
    obtain ⟨a0,k0⟩ := (contest_iff ..).mp h
    refine ⟨a0,k0,(select_iff ..).mp g,?_⟩
    rw [Bool.or_eq_true,k0,release_iff]
  · rintro ⟨a0,k0,t,b0⟩
    refine ⟨(p,k),(contest_iff ..).mpr ⟨a0,k0⟩,q,(select_iff ..).mpr t,rfl,rfl,rfl,?_⟩
    rw [← k0,← release_iff,← Bool.or_eq_true] at b0
    cases b <;> simp_all only [Bool.false_eq_true,false_iff,← ne_eq,← Bool.eq_false_iff,
      true_iff]



theorem single_iff (c : Cover) (a : Joint) (s : Input) (e : Edition) (z : Transfer.Result)
    (address : e.address = reference c s.file) (debtor : e.pact.debtor = c.original.debtor)
    (valid : e.pact.effective = .yes) (ongoing : e.closed = none) :
    (∃ y, verdict c a {s with register := [e]} = some (some e,y) ∧ y.title = z) ↔
    Portion.Presented c s.file s.filing ∧ Portion.Linked c a s.file z ∧
      e.pact.agreed.earlier a.actual.time = true := by
  rw [title_iff]
  constructor
  · rintro ⟨sel,doc,link⟩
    have eq : s.file.stop = a.actual.time := link.2.2.1
    rw [← eq]
    exact ⟨doc,link,((sel.2 e).mp rfl).2.1.2⟩
  · rintro ⟨doc,link,g⟩
    refine ⟨(select_iff ..).mp ?_,doc,link⟩
    rw [← link.2.2.1] at g
    change select (reference c s.file) s.file.stop [e] = some (some e)
    have who : e.pact.debtor = (reference c s.file).debt.debtor := debtor
    simp [select,localAt,address,proper,who,valid,g,current,ongoing,Option.all,EventKeys.distinct]



theorem changed_iff {c a s r d p k q b}
    (h : ifWaiver c a s r d = some (p,k,q,b)) :
    contest c a s r d = some (p,k) ∧
    (b ≠ k ↔ Barred c s p d ∧ LaterTerm a.actual.time q) := by
  obtain ⟨scope,k0,_,b0⟩ := (waiver_iff ..).mp h
  refine ⟨(contest_iff ..).mpr ⟨scope,k0⟩,?_⟩
  by_cases old : Barred c s p d <;> cases k <;> cases b <;> simp_all

end Dogma.Personal.Alert.NoticeRevision
