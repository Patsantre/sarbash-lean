import BEvidence

set_option autoImplicit false
namespace Life.Transfer

theorem willDifference (w : Will) :
    w.check.1 ≠ w.check.2 ↔
    w.incoming = true ∧ w.creditor = true ∧ w.original = false ∧ w.special = true := by
  obtain ⟨a,b,c,d⟩ := w
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Will.check]

theorem momentDifference (prior agreement receipt : Bool) :
    (moment prior agreement receipt).1 ≠ (moment prior agreement receipt).2 ↔
    prior = true ∧ agreement = true ∧ receipt = false := by
  cases prior <;> cases agreement <;> cases receipt <;> simp [moment]

namespace Clauses

theorem difference (c : Clauses) :
    c.contextual ≠ c.printed ↔ c.subsidiary ≠ c.effective := by
  unfold contextual printed
  cases c.subsidiary <;> cases c.effective <;> simp

theorem sameGround (c : Clauses) : c.residual = c.contextual := by
  unfold residual contextual effective
  cases c.offered <;> cases c.refused <;> cases c.subsidiary <;> rfl

theorem cautionDifference (c : Clauses) :
    c.residual ≠ c.cautious ↔
    c.subsidiary = false ∧ c.offered = true ∧ c.refused = true := by
  obtain ⟨s,r,v⟩ := c
  cases s <;> cases r <;> cases v <;> simp [residual,cautious]

theorem commonIff (c : Clauses) (b : Bool) :
    c.enlarged = some b ↔ c.allowed = true ∧ c.blocked = false ∧
    c.contextual = b ∧ c.printed = b ∧ c.residual = b ∧ c.cautious = b := by
  unfold enlarged narrow
  rw [sameGround]
  constructor
  · intro answer
    split at answer
    · rename_i agree
      split at answer
      · contradiction
      · rename_i unblocked
        simp at agree unblocked
        cases Option.some.inj answer
        exact ⟨agree.1,unblocked.1,rfl,unblocked.2.symm,rfl,agree.2.symm⟩
    · contradiction
  · rintro ⟨a,u,d,v,_,h⟩
    simp [a,u,d,v,h]

theorem exactLoss (c : Clauses) (valid : c.allowed = true) :
    c.enlarged ≠ c.narrow ↔
    c.subsidiary = false ∧ c.offered = true ∧ c.refused = true := by
  rw [← cautionDifference]
  constructor
  · intro diff same
    simp [enlarged,valid,same] at diff
  · intro diff
    obtain ⟨s,r,v⟩ := c
    obtain ⟨hs,hr,hv⟩ := (cautionDifference _).mp diff
    change s = false at hs
    change r = true at hr
    change v = true at hv
    subst s r v
    exact nofun


def NoOffer (c : Clauses) : Prop := c.offered = false ∧ c.refused = false
def Veto (c : Clauses) : Prop := c.offered = true ∧ c.refused = true

theorem exactPair (a b : Clauses) (ha : a.allowed = true) (hb : b.allowed = true)
    (s : a.subsidiary = b.subsidiary) (e : a.effective = b.effective) :
    a.enlarged ≠ b.enlarged ↔ a.subsidiary = false ∧
      ((a.NoOffer ∧ b.Veto) ∨ (a.Veto ∧ b.NoOffer)) := by
  obtain ⟨s₁,r₁,v₁⟩ := a
  obtain ⟨s₂,r₂,v₂⟩ := b
  change s₁ = s₂ at s
  subst s₂
  cases r₁ <;> cases v₁ <;> cases r₂ <;> cases v₂ <;>
    simp [allowed,effective] at ha hb e
  all_goals cases s₁ <;>
    simp [NoOffer,Veto,enlarged,allowed,residual,cautious,narrow,blocked,effective,
      contextual,printed]

end Clauses



inductive BaseMode where
  | solidary | subsidiary | released
  deriving Repr, DecidableEq

def Realizes (c : Clauses) (m : BaseMode) : Prop :=
  (m = .subsidiary ↔ c.subsidiary = true) ∧ (m = .released ↔ c.effective = true)

theorem threeModes (c : Clauses) :
    ((∃ m, Realizes c m) ↔ c.blocked = false) ∧
    (∀ m, Realizes c m → (m = .solidary ↔ c.contextual = true)) ∧
    (∀ m n, Realizes c m → Realizes c n → m = n) := by
  unfold Realizes Clauses.blocked Clauses.contextual
  constructor
  · cases c.subsidiary <;> cases c.effective
    · exact ⟨fun _ => rfl, fun _ => ⟨.solidary,by simp⟩⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨.released,by simp⟩⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨.subsidiary,by simp⟩⟩
    · constructor
      · rintro ⟨m,h⟩
        cases m <;> simp at h
      · exact nofun
  constructor
  · intro m
    cases m <;> cases c.subsidiary <;> cases c.effective <;> simp
  · intro m n
    cases m <;> cases n <;> cases c.subsidiary <;> cases c.effective <;> simp

theorem printedClash (c : Clauses) (one : c.subsidiary ≠ c.effective) :
    ¬∃ m, Realizes c m ∧ (c.printed = true → m = .solidary) := by
  rintro ⟨m,hm,lit⟩
  have ex := (threeModes c).2.1 m hm
  unfold Clauses.printed at lit
  unfold Clauses.contextual at ex
  cases hs : c.subsidiary <;> cases he : c.effective <;> simp_all

theorem doubleOpen (p : Premises) (determined : p.release = .establishedUnlessDeclined)
    (priority : p.priority = .unresolved) (c : Clauses) :
    resolve p c = .priorityOpen ↔
      c.subsidiary = true ∧ c.offered = true ∧ c.refused = false := by
  obtain ⟨s,r,v⟩ := c
  cases s <;> cases r <;> cases v <;> cases w : p.wording <;> cases q : p.afterRefusal <;>
    simp [resolve,determined,priority,w,q,Clauses.effective,Clauses.blocked]

theorem doubleChoices (p : Premises) (determined : p.release = .establishedUnlessDeclined) :
    let c : Clauses := ⟨true,true,false⟩
    c.contextual = false ∧ c.printed = false ∧ c.enlarged = none ∧
    (¬ ∃ m, Realizes c m) ∧
    resolve {p with priority := .releaseFirst} c = .released ∧
    resolve {p with priority := .subsidiaryFirst} c = .subsidiary ∧
    resolve {p with wording := .contextual} {c with refused := true} = .subsidiary := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_⟩
  · rw [(threeModes _).1]
    exact nofun
  all_goals simp [resolve,determined,Clauses.effective,Clauses.blocked]

theorem refusalModes (p : Premises) (s : Bool) :
    resolve {p with wording := .contextual} ⟨s,true,true⟩ =
        if s then .subsidiary
        else if p.afterRefusal == .cautious then .retained else .solidary := by
  cases s <;> simp [resolve,Clauses.effective,Clauses.blocked]

theorem refusalNotVetoOfNew (r : Result) (s : Bool)
    (phase : r.phase = .acceptance ⟨s,true,true⟩) :
    r.original = some true ∧ r.incoming = some true ∧ r.exited = some false := by
  cases s <;> cases w : r.premises.wording <;> cases q : r.premises.afterRefusal <;>
    simp [Result.original,Result.incoming,Result.active,Result.exited,phase,resolve,w,q,
      Clauses.effective,Clauses.blocked]

theorem acceptanceAllowed (r : Result) (c : Clauses) (phase : r.phase = .acceptance c) :
    c.allowed = true := by
  obtain ⟨_,a,_,_,_,rfl⟩ := (acceptanceIff _ _).mp phase
  cases h : a.offered <;> simp [Evidence.clauses,Evidence.refusedFor,h,Clauses.allowed]


def EffectiveDecline (h : History) (a : Pact) : Prop :=
  ∃ x ∈ h.events, x.debt = h.terms.debt ∧ x.day ≤ h.asOf ∧
    x.fact = .releaseDeclined a.src.id true ∧ a.src.precedes (mark x) = true

theorem declineIff (x : Event) (d : Decline) :
    declineOf x = some d ↔
    d.src = mark x ∧ x.fact = .releaseDeclined d.agreement d.effective := by
  cases d
  cases h : x.fact <;> simp [declineOf,h,eq_comm]

theorem refusedIff (h : History) (a : Pact) :
    (collect (visible h)).refusedFor a = true ↔
    a.offered = true ∧ EffectiveDecline h a := by
  simp only [Evidence.refusedFor, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨offer,d,hd,⟨target,pre⟩,eff⟩
    obtain ⟨x,hx,dx,tx,fx⟩ := (sourceIff h declineOf d).mp hd
    obtain ⟨mx,f⟩ := (declineIff _ _).mp fx
    rw [target,eff] at f
    rw [mx] at pre
    exact ⟨offer,x,hx,dx,tx,f,pre⟩
  · rintro ⟨offer,x,hx,dx,tx,f,pre⟩
    exact ⟨offer,⟨mark x,a.src.id,true⟩,(sourceIff h declineOf _).mpr
      ⟨x,hx,dx,tx,(declineIff _ _).mpr ⟨rfl,f⟩⟩,⟨rfl,pre⟩,rfl⟩

def Loss (r : Result) : Prop :=
  ∃ c, r.comparison? = some c ∧ c.enlarged ≠ c.narrow


theorem historyLossIff (h : History) (p : Premises) :
    Loss (evaluate h p) ↔ Ready (evaluate h p) ∧
      ∃ a, (collect (visible h)).pacts.head? = some a ∧ a.route = .creditorAndIncoming ∧
      h.terms.business = true ∧ a.subsidiary = false ∧ a.offered = true ∧
      EffectiveDecline h a := by
  constructor
  · rintro ⟨c,hc,loss⟩
    obtain ⟨accept,valid,_⟩ := (comparisonGate _ _).mp hc
    obtain ⟨ready,a,head,route,business,rfl⟩ := (acceptanceIff _ _).mp accept
    obtain ⟨hs,ho,hv⟩ := (Clauses.exactLoss _ valid).mp loss
    exact ⟨ready,a,head,route,business,hs,ho,((refusedIff h a).mp hv).2⟩
  · rintro ⟨ready,a,head,route,business,hs,ho,hx⟩
    have c : (collect (visible h)).clauses a = ⟨false,true,true⟩ := by
      simp only [Evidence.clauses,hs,ho,(refusedIff h a).mpr ⟨ho,hx⟩]
    have accept : (evaluate h p).phase = .acceptance ⟨false,true,true⟩ :=
      (acceptanceIff _ _).mpr ⟨ready,a,head,route,business,c⟩
    refine ⟨⟨false,true,true⟩,(comparisonGate _ _).mpr ⟨accept,rfl,?_⟩,by exact nofun⟩
    cases q : (evaluate h p).premises.afterRefusal <;>
      simp [resolve,q,Clauses.blocked,Clauses.effective]

theorem openPriorityFates (r : Result) (c : Clauses)
    (h : r.phase = .acceptance c) (openQuestion : resolve r.premises c = .priorityOpen) :
    r.original = none ∧ r.exited = none ∧ r.incoming = some true ∧ r.active = some true := by
  simp [Result.original,Result.exited,Result.incoming,Result.active,h,openQuestion]

theorem samePairDifferentFates (r : Result) (h : r.phase = .acceptance ⟨true,true,false⟩)
    (release : r.premises.release = .establishedUnlessDeclined) :
    ({r with premises := {r.premises with priority := .releaseFirst}} : Result).original =
      some false ∧
    ({r with premises := {r.premises with priority := .subsidiaryFirst}} : Result).original =
      some true := by
  have unchanged (priority : Priority) :
      ({r with premises := {r.premises with priority := priority}} : Result).phase = r.phase :=
    rfl
  simp only [Result.original, unchanged, h]
  simp [resolve,release,Clauses.effective,Clauses.blocked]


theorem historyPriorityIff (h : History) (p : Premises)
    (established : p.release = .establishedUnlessDeclined)
    (priority : p.priority = .unresolved) :
    (evaluate h p).mode? = some .priorityOpen ↔ Ready (evaluate h p) ∧
      ∃ a, (collect (visible h)).pacts.head? = some a ∧ a.route = .creditorAndIncoming ∧
        h.terms.business = true ∧ a.subsidiary = true ∧ a.offered = true ∧
        ¬ EffectiveDecline h a := by
  constructor
  · intro mode
    unfold Result.mode? at mode
    cases ph : (evaluate h p).phase <;> rw [ph] at mode <;> try contradiction
    rename_i c
    obtain ⟨ready,a,head,route,business,rfl⟩ := (acceptanceIff _ _).mp ph
    obtain ⟨hs,ho,hv⟩ := (doubleOpen p established priority _).mp (Option.some.inj mode)
    refine ⟨ready,a,head,route,business,hs,ho,fun decline => ?_⟩
    have seen := (refusedIff h a).mpr ⟨ho,decline⟩
    exact Bool.noConfusion (seen.symm.trans hv)
  · rintro ⟨ready,a,head,route,business,hs,ho,noDecline⟩
    have hv : (collect (visible h)).refusedFor a = false := by
      apply (Bool.not_eq_true _).mp
      intro seen
      exact noDecline ((refusedIff h a).mp seen).2
    have ph : (evaluate h p).phase = .acceptance ((collect (visible h)).clauses a) :=
      (acceptanceIff _ _).mpr ⟨ready,a,head,route,business,rfl⟩
    rw [Result.mode?,ph]
    exact congrArg some ((doubleOpen p established priority _).mpr ⟨hs,ho,hv⟩)

theorem oldCoverInputIff (r : Result) (v : Bool) :
    r.oldCoverRefusal? = some v ↔
      ∃ c, r.comparison? = some c ∧ c.offered = true ∧ c.refused = v ∧
        r.exited = some (!v) := by
  unfold Result.oldCoverRefusal?
  cases r.comparison? with
  | none => simp
  | some c =>
    simp
    constructor
    · rintro ⟨⟨ho,he⟩,rfl⟩
      exact ⟨ho,rfl,he⟩
    · rintro ⟨ho,rfl,he⟩
      exact ⟨⟨ho,he⟩,rfl⟩

theorem unknownExitNoInput (r : Result) (unknown : r.exited = none) :
    r.oldCoverRefusal? = none := by
  cases hv : r.oldCoverRefusal? with
  | none => rfl
  | some v =>
    obtain ⟨_,_,_,_,exited⟩ := (oldCoverInputIff r v).mp hv
    rw [unknown] at exited
    contradiction

end Life.Transfer
