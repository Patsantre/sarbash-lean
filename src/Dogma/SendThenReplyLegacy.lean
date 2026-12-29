import Dogma.SendThenReplyCover




set_option autoImplicit false
namespace Dogma.SendThenReply
open Personal.NewParty Personal.NewParty.Exact Assumption.Protection Life.Surety

theorem exact_reply_iff (x cut a) (h : Ordered x cut) :
    reply .dispatch x cut a = true ↔
      Timely .dispatch x cut a ∧ (served x).earlier (whenGiven a) = true := by
  have before : (served x).earlier (whenGiven a) = true →
      (sent x).earlier (whenGiven a) = true := by
    have u := h.2.2.1
    simp only [Moment.through_iff,Moment.before_iff] at *
    omega
  rw [reply_iff]
  constructor
  · rintro ⟨i,j,k,b,g,t,w,l⟩
    exact ⟨⟨i,j,k,b,g,before t,w,l⟩,t⟩
  rintro ⟨⟨i,j,k,b,g,_,w,l⟩,t⟩
  exact ⟨i,j,k,b,g,t,w,l⟩

def Between (x : Course) (cut : Moment) (rs : List Answer) : Prop :=
  ∃ a ∈ rs, Timely .dispatch x cut a ∧ (whenGiven a).through (served x) = true

theorem split_approval (m x cut e qs rs) (h : Ordered x cut) :
    Approved m ⟨.dispatch,.expression⟩ x cut e qs rs ↔
      Approval m .dispatch x cut qs rs ∨ Between x cut rs := by
  constructor
  · rintro (q | ⟨a,i,y,_⟩)
    · exact .inl (.inl q)
    by_cases v : (served x).earlier (whenGiven a) = true
    · exact .inl (.inr ⟨a,i,(reply_iff ..).mp ((exact_reply_iff _ _ _ h).mpr ⟨y,v⟩)⟩)
    refine .inr ⟨a,i,y,?_⟩
    simp only [Moment.through_iff,Moment.before_iff] at v ⊢
    omega
  rintro ((q | ⟨a,i,k⟩) | ⟨a,i,y,_⟩)
  · exact .inl q
  · exact .inr ⟨a,i,((exact_reply_iff _ _ _ h).mp ((reply_iff ..).mpr k)).1,.inl rfl⟩
  · exact .inr ⟨a,i,y,.inl rfl⟩



theorem exact_difference_iff (m x cut e qs rs) (h : Ordered x cut) (c : Causal e rs) :
    assess m ⟨.dispatch,.expression⟩ x cut e qs rs ≠ decision m .dispatch x cut qs rs ↔
    ¬Approval m .dispatch x cut qs rs ∧ Between x cut rs := by
  have a := (accepts_iff m ⟨.dispatch,.expression⟩ x cut e qs rs).trans
    (split_approval _ _ _ _ _ _ h)
  have b := approved m .dispatch x cut qs rs
  simp only [assess,decision,(ordered_iff ..).mpr h,(causal_iff ..).mpr c,Bool.true_and,
    if_true, gap,show (Effect.expression == .communication) = false from rfl,Bool.false_and]
  by_cases o : Approval m .dispatch x cut qs rs
  · simp [(a.mpr (.inl o)),(b.mpr o),o]
  have no := mt b.mp o
  by_cases t : Between x cut rs
  · simp [a.mpr (.inr t),no,o,t]
    split <;> decide
  have absent := mt a.mp (not_or.mpr ⟨o,t⟩)
  simp [absent,no,t]

namespace Comparison
open Assumption.Protection.Backup

theorem old_at_point (m k v f p q) (h : InScope f p q) :
    surety m k v f p =
    (decision m k p.course f.atTime p.early p.later).map (fun s => result v q (value s)) := by
  obtain ⟨a,b,c,_⟩ := h
  cases l : decision m k p.course f.atTime p.early p.later <;>
    simp [surety,b,title,(extract ..).mpr a,(located ..).mpr c,guard,Backup.reply,l]

theorem reflects (v q) (a b : Option Status) :
    a.map (fun s => result v q (value s)) ≠ b.map (fun s => result v q (value s)) ↔
      a ≠ b := by
  cases a with
  | none => cases b <;> simp
  | some s =>
    cases b with
    | none => simp
    | some t => cases s <;> cases t <;> simp [Backup.result,value]

theorem cover_difference_iff (m v f p d q) (h : InScope f p q)
    (k : Ordered p.course f.atTime) (c : Causal (mail f d) p.later) :
    review m ⟨.dispatch,.expression⟩ v f p d ≠ surety m .dispatch v f p ↔
    ¬Approval m .dispatch p.course f.atTime p.early p.later ∧
      Between p.course f.atTime p.later := by
  rw [at_point _ _ _ _ _ _ _ h,old_at_point _ _ _ _ _ _ h,reflects]
  exact exact_difference_iff _ _ _ _ _ _ k c

end Comparison

namespace Daily
open Obligations.Surety.Change


def transfer (x : Course) (who : Person) (day : Nat) : Transfer Person :=
  {successor := x.notice.incoming, effectiveOn := x.transfer.day,
   notice := some ⟨x.notice.dispatch,last .dispatch x.notice, Nat.le_add_right ..⟩,
   expressConsent := some (who,day)}

def outcome (x : Course) (who day old now : Nat) :=
  ((Succession.debtTransfer (transfer x who day)).atDay old now).standing

def standing : Status → Standing
  | .stays => .continues
  | .waiting => .awaitingConsent
  | .gone => .ended

theorem outcome_eq (x who day old now) (h : x.transfer.day ≤ now) :
    outcome x who day old now =
      if who = x.notice.incoming ∧ day ≤ now ∧ day ≤ last .dispatch x.notice
      then .continues else if last .dispatch x.notice < now then .ended else .awaitingConsent := by
  simp [outcome,transfer,Succession.atDay,Nat.not_lt.mpr h,Option.any,and_assoc]



def ForNew (x : Course) (a : Answer) : Prop :=
  a.body.security = x.notice.security ∧ a.body.transfer = x.notice.transfer ∧
  a.body.person = x.notice.person ∧ a.body.explicit = true ∧
  ∃ xs, a.body.circle = some xs ∧ x.notice.incoming ∈ xs

theorem daily_difference_iff (m x cut creditor a old) (h : Ordered x cut) (f : ForNew x a) :
    (assess m ⟨.dispatch,.expression⟩ x cut ⟨creditor,unreported⟩ [] [a]).map standing ≠
      some (outcome x x.notice.incoming a.body.day old cut.day) ↔
    a.body.day ≤ cut.day ∧ a.body.day ≤ last .dispatch x.notice ∧
      ((sent x).earlier (whenGiven a) = false ∨ (whenGiven a).through cut = false) := by
  have t : x.transfer.day ≤ cut.day := by
    have u := Moment.through_iff .. |>.mp h.1
    omega
  have b := fun (u : (whenGiven a).through cut = true) => (Moment.through_iff ..).mp u
  have incl : (whenGiven a).through cut = true → a.body.day ≤ cut.day := by
    intro u
    have i := b u
    simp only [whenGiven] at i
    omega
  obtain ⟨i,j,k,u,xs,g,v⟩ := f
  rw [outcome_eq _ _ _ _ _ t]
  simp [assess,accepts,gap,coherent,effective,unreported,eligible,i,j,k,u,g,v,
    (ordered_iff ..).mpr h,start,Option.any]
  cases z : (whenGiven a).through cut
  · simp
    split <;> split <;> simp [standing] <;> omega
  have good := incl z
  cases (sent x).earlier (whenGiven a) <;> simp [good]
  all_goals
    split <;> try split
    all_goals simp [standing] <;> omega

end Daily
end Dogma.SendThenReply
