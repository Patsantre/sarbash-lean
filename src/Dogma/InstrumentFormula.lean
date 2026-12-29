import Dogma.InstrumentEvidence



set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord.Closing.Instrument.Variable

def known (a : Case) :=
  Intake.left a.dispatch a.cut && (atIssue a).through a.cut &&
    Certificate.examine (page a) (text a).parties.guarantor a.marks .yes == .accepted &&
    match (page a).text.review with
    | .ok (.independent z) => decide (z.issued ≤ (atIssue a).day)
    | _ => false

def Origin (a : Case) :=
  Intake.Left a.dispatch a.cut ∧ (atIssue a).through a.cut=true ∧
  Certificate.Verified (page a) (text a).parties.guarantor a.marks .yes ∧
  ∃ z, (page a).text.review=.ok (.independent z) ∧ z.issued ≤ (atIssue a).day

theorem known_iff (a) : known a=true ↔ Origin a := by
  simp only [known,Origin,Bool.and_eq_true,beq_iff_eq,Intake.left_iff,
    Certificate.verified_iff,and_assoc]
  cases j : (page a).text.review with
  | error e => simp
  | ok t => cases t <;> simp

theorem fromOld (a) (h : Established a) : Origin a := by
  obtain ⟨p,i,_,m⟩ := h
  obtain ⟨v,z,s,_,_,_,_,t,_⟩ := (Certificate.nominal ..).mp m
  exact ⟨p,i,v,z,s,t⟩

def security (a : Case) (d : Certificate.Paper) : Option Bool :=
  if known a && d == page a then some false else none

theorem status (a d b) : security a d = some b ↔ Origin a ∧ d=page a ∧ b=false := by
  unfold security
  split <;> rename_i h <;> simp only [Bool.and_eq_true,beq_iff_eq,known_iff] at h
  · exact ⟨fun p => ⟨h.1,h.2,(Option.some.inj p).symm⟩,fun p => congrArg some p.2.2.symm⟩
  · exact ⟨(fun p => by cases p),fun p => (h ⟨p.1,p.2.1⟩).elim⟩

def observe (x : File) (s : Shown) : Option Bool :=
  if known x.source && s.person==(text x.source).parties.named &&
     s.paper==page x.source && s.whenSeen==x.source.cut then
    if inHand x s then some true
    else if s.original==.no then some false else none
  else none

theorem testimony (x s) : observe x s=some true ↔ Origin x.source ∧ inHand x s=true := by
  have w (h : inHand x s=true) :
      s.person=(text x.source).parties.named ∧ s.paper=page x.source ∧
      s.whenSeen=x.source.cut := by
    simp only [inHand,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
    exact ⟨h.1,h.2.1,h.2.2.2.1⟩
  cases p : inHand x s
  · simp [observe,p]
    split <;> simp <;> split <;> simp
  · obtain ⟨a,b,c⟩ := w p
    simp [observe,p,a,b,c,known_iff]

theorem copy (x s) : observe x s=some false ↔ Origin x.source ∧
    s.person=(text x.source).parties.named ∧ s.paper=page x.source ∧
    s.whenSeen=x.source.cut ∧ s.original=.no := by
  unfold observe
  split <;> rename_i k <;> simp only [Bool.and_eq_true,beq_iff_eq,known_iff] at k
  · obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := k
    by_cases h : s.original=.no
    · have f : inHand x s=false := by simp [inHand,h]
      simp [a,b,c,d,h,f]
    · cases inHand x s <;> simp [h]
  · exact iff_of_false (by intro e; cases e) (fun h =>
      k ⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2.1⟩)

def amount (a : Case) (feed : Feed) :=
  if known a then Certificate.inspect (page a) (text a).parties.guarantor a.marks .yes
    (Intake.chronology a.dispatch feed a.cut) a.cut
  else none

theorem value_iff (a f n) : amount a f=some (.nominal n) ↔
    Origin a ∧ ∃ z, (page a).text.review=.ok (.independent z) ∧
      ∃ w, (Intake.chronology a.dispatch f a.cut).windowAt z
           (.atMoment ⟨a.cut.day,a.cut.pos⟩)=.ok (some w) ∧
           w.first≤a.cut.day ∧ a.cut.day≤w.last ∧ z.issued≤a.cut.day ∧
           Settlement.Calculates (Intake.chronology a.dispatch f a.cut).observed a.cut.day z.quantity n := by
  by_cases h : known a=true
  · have q := (known_iff ..).mp h
    simp only [amount,if_pos h,Certificate.nominal,q,q.2.2.1]
  · simp [amount,←known_iff,h]

def answer (r : Reading) (x : File) (s : Option Shown) :=
  (security x.source (page x.source),s.bind (observe x),(report r x).map Prod.fst)

theorem end_iff (r x s b) : (answer r x s).2.2=some b ↔
    Fit r x ∧ (b=true ↔ Ended r x x.source.cut) := Instrument.result r x s b

theorem externalLimit (x : File) (s : Shown) (n : Nat) (f : Feed) :
    let y := {x with source:={x.source with limit:=n}}
    (security y.source s.paper,observe y s,amount y.source f)=
    (security x.source s.paper,observe x s,amount x.source f) := rfl

theorem previous (r) (x : File) (s) (i : Established x.source) :
    answer r x s = decideEnd r x s := by
  have k := (known_iff ..).mpr (fromOld _ i)
  have u := (issue_iff ..).mpr i
  cases s <;> simp [answer,decideEnd,security,observe,Instrument.security,Instrument.observe,k,u,Option.bind]
end Dogma.Guarantee.End.Accord.Closing.Instrument.Variable
