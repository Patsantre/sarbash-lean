import Dogma.GuaranteePossession



set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord.Closing.Instrument

def issue (a : Case) :=
  let t := atIssue a
  Intake.left a.dispatch a.cut && t.through a.cut && decide (0<a.limit) &&
  Certificate.inspect (page a) (text a).parties.guarantor a.marks .yes
    (Intake.chronology a.dispatch silent t) t==some (Intake.Result.nominal a.limit)

def Established (a : Case) :=
  let t := atIssue a
  Intake.Left a.dispatch a.cut ∧ t.through a.cut=true ∧ 0<a.limit ∧
  Certificate.inspect (page a) (text a).parties.guarantor a.marks .yes
    (Intake.chronology a.dispatch silent t) t=some (.nominal a.limit)
theorem issue_iff (a) : issue a=true ↔ Established a := by
  simp [issue,Established,Intake.left_iff,and_assoc]
theorem origin (r x) (p : Fit r x) : Established x.source := by
  exact ⟨p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2.1⟩



def security (a : Case) (d : Certificate.Paper) : Option Bool :=
  if issue a && d==page a then some false else none

theorem status (a d b) : security a d=some b ↔
    Established a ∧ d=page a ∧ b=false := by
  unfold security
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,issue_iff] at h
    exact ⟨fun p => ⟨h.1,h.2,(Option.some.inj p).symm⟩,fun p => congrArg some p.2.2.symm⟩
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,issue_iff] at h
    exact ⟨(fun p => by cases p), fun p => False.elim (h ⟨p.1,p.2.1⟩)⟩
theorem determined (a d b) (p : security a d=some b) :
    b=false ∧ Certificate.Verified d (text a).parties.guarantor a.marks .yes ∧
    ∃ z, d.text.review=.ok (.independent z) := by
  obtain ⟨g,rfl,rfl⟩ := (status ..).mp p
  obtain ⟨s,z,u,_⟩ := (Certificate.nominal ..).mp g.2.2.2
  exact ⟨rfl,s,z,u⟩




def observe (x : File) (s : Shown) : Option Bool :=
  if issue x.source && s.person==(text x.source).parties.named && s.paper==page x.source &&
      s.whenSeen==x.source.cut then
    if inHand x s then some true
    else if s.original==.no then some false else none
  else none
theorem testimony (x s) : observe x s=some true ↔ Established x.source ∧ inHand x s=true := by
  have w (h : inHand x s=true) :
      s.person=(text x.source).parties.named ∧ s.paper=page x.source ∧
      s.whenSeen=x.source.cut := by
    simp only [inHand,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
    exact ⟨h.1,h.2.1,h.2.2.2.1⟩
  cases p : inHand x s
  · simp [observe,p]
    split <;> simp <;> split <;> simp
  · obtain ⟨i,j,k⟩ := w p
    simp [observe,p,i,j,k,issue_iff]
theorem witness (x s) (h : observe x s=some true) :
    security x.source s.paper=some false ∧
    Certificate.Verified s.paper (text x.source).parties.guarantor x.source.marks .yes := by
  obtain ⟨a,b⟩ := (testimony ..).mp h
  simp only [inHand,Bool.and_eq_true,beq_iff_eq,and_assoc] at b
  have p := (status ..).mpr ⟨a,b.2.1,rfl⟩
  exact ⟨p,(determined _ _ _ p).2.1⟩


def decideEnd (r : Reading) (x : File) (s : Option Shown) :=
  (security x.source (page x.source),s.bind (observe x),(report r x).map Prod.fst)
theorem independent (r x s u) : (decideEnd r x s).2.2=(decideEnd r x u).2.2 := rfl
theorem result (r x s b) : (decideEnd r x s).2.2=some b ↔
    Fit r x ∧ (b=true ↔ Ended r x x.source.cut) := by
  have e : reasons r x x.source.cut=b ↔ (b=true ↔ Ended r x x.source.cut) := by
    rw [←reasons_iff]; cases reasons r x x.source.cut <;> cases b <;> simp
  by_cases h : valid r x=true
  · simp [decideEnd,report,h,←fit_iff,e]
  · simp [decideEnd,report,h,←fit_iff]
end Dogma.Guarantee.End.Accord.Closing.Instrument
