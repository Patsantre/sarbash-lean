import Dogma.GuaranteeChange



set_option autoImplicit false
namespace Dogma.Guarantee.Revision.Redraft
deriving instance DecidableEq for Authority, Proposal

structure Edition where
  number : Key
  content : Undertaking
  right : Authority
  deriving DecidableEq

inductive Instrument where
  | replacement (fresh : Undertaking)
  | addition (newSum : Nat)
  deriving DecidableEq

structure Amendment where
  source : Edition
  next : Key
  offer : Proposal
  paper : Instrument
  deriving DecidableEq

structure Endorsement where
  approved : Amendment
  notice : Consent

def changeSum (x : Undertaking) (k : Nat) := {x with quantity:=.fixed k}

def issued (w : Amendment) :=
  let q := w.source.content
  match w.paper with
  | .replacement fresh => fresh
  | .addition n => changeSum q n

def matchesText (w : Amendment) (n : Nat) :=
  match w.paper with
  | .replacement fresh => w.offer.how==Method.replacement && fresh==changeSum w.source.content n
  | .addition k => w.offer.how==Method.addition && k==n
def Text (w : Amendment) (n : Nat) :=
  (w.offer.how=.replacement ∧ w.paper=.replacement (changeSum w.source.content n)) ∨
  (w.offer.how=.addition ∧ w.paper=.addition n)

theorem text_iff (w n) : matchesText w n=true ↔ Text w n := by
  cases h : w.paper <;> simp [Text,matchesText,h]

theorem reconstructed (w n) (g : Text w n) :
    issued w=changeSum w.source.content n := by
  rcases g with ⟨_,r⟩|⟨_,r⟩ <;> simp [issued,r]

def copies (w : Amendment) (cs : List Endorsement) :=
  (cs.filter fun c => c.approved==w).map Endorsement.notice

theorem copy_iff (w cs x) : x ∈ copies w cs ↔ ∃ c ∈ cs, c.approved=w ∧ c.notice=x := by
  simp [copies,List.mem_map,List.mem_filter,and_assoc]

def sound (v : Edition) (w : Amendment) (old n : Nat) :=
  w.source==v && w.next != v.number && v.content.quantity==.fixed old &&
  w.offer.action==.set n && w.offer.mode != .speech && matchesText w n

def replacement (v : Edition) (w : Amendment) (old : Nat) (es : List Key)
    (cs : List Endorsement) (cut : Moment) (clock : Clock) : Option Edition :=
  match w.offer.action with
  | .cancel => none
  | .set n =>
    if sound v w old n &&
       decideChange v.content w.offer v.right old es (copies w cs) cut clock==.granted
    then some ⟨w.next,issued w,v.right⟩ else none

def Ready (v : Edition) (w : Amendment) (old n : Nat) (es : List Key)
    (cs : List Endorsement) (cut : Moment) (clock : Clock) :=
  w.source=v ∧ w.next≠v.number ∧ v.content.quantity=.fixed old ∧
  w.offer.action=.set n ∧ w.offer.mode≠.speech ∧ Text w n ∧
  authorized v.content w.offer v.right old es=true ∧ format v.right w.offer=true ∧
  w.offer.delivered.through cut=true ∧ (v.right.approval=false ∨
    ∃ c ∈ cs, c.approved=w ∧ accepted v.content w.offer clock cut c.notice=true)

theorem ready_iff (v w old n es cs cut clock) :
    (sound v w old n && decideChange v.content w.offer v.right old es (copies w cs) cut clock==.granted)=true
    ↔ Ready v w old n es cs cut clock := by
  have h : (∃ c ∈ copies w cs, accepted v.content w.offer clock cut c=true) ↔
      ∃ c ∈ cs, c.approved=w ∧ accepted v.content w.offer clock cut c.notice=true := by
    constructor
    · rintro ⟨c,m,r⟩
      obtain ⟨x,k,t,rfl⟩ := (copy_iff ..).mp m
      exact ⟨x,k,t,r⟩
    · rintro ⟨c,m,r,u⟩; exact ⟨_,(copy_iff ..).mpr ⟨c,m,r,rfl⟩,u⟩
  unfold Ready
  rw [←h]
  simp only [sound,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,text_iff,approval_iff,
    accepted,decide_eq_true_eq,and_assoc]

theorem replace_iff (v w old es cs cut clock z) :
    replacement v w old es cs cut clock=some z ↔
    ∃ n, Ready v w old n es cs cut clock ∧ z=⟨w.next,changeSum v.content n,v.right⟩ := by
  constructor
  · unfold replacement
    cases w.offer.action with
    | cancel => intro h;cases h
    | set n =>
      simp only
      split
      · rename_i g
        intro h
        have p := (ready_iff ..).mp g
        have same := reconstructed w n p.2.2.2.2.2.1
        rw [p.1] at same
        exact ⟨n,p,by rw [←Option.some.inj h,same]⟩
      · intro h;cases h
  · rintro ⟨n,r,rfl⟩
    have same := reconstructed w n r.2.2.2.2.2.1
    rw [r.1] at same
    simp only [replacement,r.2.2.2.1,if_pos ((ready_iff ..).mpr r),same]

theorem approval {v w old es cs cut clock z}
    (h : replacement v w old es cs cut clock=some z) (req : v.right.approval=true) :
    ∃ e ∈ cs, e.approved=w ∧ e.approved.source=v ∧
      accepted v.content w.offer clock cut e.notice=true := by
  obtain ⟨_,⟨a,_,_,_,_,_,_,_,_,r|⟨c,m,d,p⟩⟩,_⟩ := (replace_iff ..).mp h
  · simp [req] at r
  · exact ⟨c,m,d,d ▸ a,p⟩

theorem whatStayed {v w old es cs cut clock z}
    (h : replacement v w old es cs cut clock=some z) :
    z.content.id=v.content.id ∧ z.content.secured=v.content.secured ∧
    z.content.parties=v.content.parties ∧ z.content.last=v.content.last ∧
    z.content.trigger=v.content.trigger ∧ z.right=v.right := by
  obtain ⟨_,_,rfl⟩ := (replace_iff ..).mp h
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Revision.Redraft
