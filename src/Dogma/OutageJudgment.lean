import Dogma.OutageShare
set_option autoImplicit false
namespace Dogma.Injury.Estimate.Outage.Share

structure Basis where
  episode : Key
  loss : Moment
  ascertained : Moment
  clients : List Client
  fact : Evidence
  cause : Evidence
  deriving DecidableEq, Repr
structure Hearing where
  atTime : Moment
  evidence : Basis
  order : Order
  deriving DecidableEq, Repr



def sameBasis (a b : Basis) :=
  a.episode==b.episode && a.loss==b.loss && a.ascertained==b.ascertained &&
    a.fact==b.fact && a.cause==b.cause &&
    Many.distinct (a.clients.map Client.who) && Many.distinct (b.clients.map Client.who) &&
    a.clients.all (fun x => decide (x ∈ b.clients)) &&
    b.clients.all (fun x => decide (x ∈ a.clients))

theorem matching (a b) : sameBasis a b=true ↔
    a.episode=b.episode ∧ a.loss=b.loss ∧ a.ascertained=b.ascertained ∧
    a.fact=b.fact ∧ a.cause=b.cause ∧
    Many.Distinct (a.clients.map Client.who) ∧ Many.Distinct (b.clients.map Client.who) ∧
    ∀ x, x ∈ a.clients ↔ x ∈ b.clients := by
  simp only [sameBasis,Bool.and_eq_true,beq_iff_eq,Many.distinct_iff,
    List.all_eq_true,decide_eq_true_eq,and_assoc]
  repeat' (apply and_congr_right;intro)
  exact ⟨fun h x => ⟨h.1 x,h.2 x⟩,fun h => ⟨fun x => (h x).mp,fun x => (h x).mpr⟩⟩



def valid (r : Rule) (f : Basis) (s : Moment) (e : Hearing) :=
  sameBasis e.evidence f && f.ascertained.through e.atTime && e.atTime.through e.order.known &&
  e.order.known.through s && compatible r f.clients e.order.units
def use (r : Rule) (f : Basis) (s : Moment) (e : Option Hearing) :=
  (e.filter (valid r f s)).map Hearing.order

def decideCase (r : Rule) (f : Basis) (s : Moment) (e : Option Hearing) (asked : Nat) :=
  if f.loss.through f.ascertained && f.ascertained.through s then
    decideClaim f.episode s f.fact f.cause asked (some false) (use r f s e)
  else Outcome.unsettled

theorem order (r f s e n) : use r f s e=some n ↔
    ∃ h, e=some h ∧ sameBasis h.evidence f=true ∧ f.ascertained.through h.atTime=true ∧
      h.atTime.through h.order.known=true ∧ h.order.known.through s=true ∧
      compatible r f.clients h.order.units=true ∧ h.order=n := by
  cases e with
  | none => simp [use,Option.filter]
  | some h =>
    cases v : valid r f s h <;> simp [use,Option.filter,v]
    · intro a b c d z
      simp [valid,a,b,c,d,z] at v
    · simp only [valid,Bool.and_eq_true,beq_iff_eq,and_assoc] at v
      simp [v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2]

theorem permitted (r f s e a n) : decideCase r f s e a=.approximate n ↔
    f.loss.through f.ascertained=true ∧ f.ascertained.through s=true ∧
    f.fact=.yes ∧ f.cause=.yes ∧
    ∃ h, e=some h ∧ sameBasis h.evidence f=true ∧ f.ascertained.through h.atTime=true ∧
      h.atTime.through h.order.known=true ∧ h.order.known.through s=true ∧
      compatible r f.clients h.order.units=true ∧ h.order.episode=f.episode ∧
      h.order.heardAll=true ∧ h.order.fair=true ∧ h.order.proportionate=true ∧
      0<n ∧ h.order.units=n := by
  unfold decideCase
  split
  · rename_i g
    obtain ⟨l,t⟩ := (Bool.and_eq_true ..).mp g
    simp only [l,t,true_and,causal,judicial,order]
    apply and_congr_right;intro _
    apply and_congr_right;intro _
    constructor
    · rintro ⟨_,⟨h,x,u,y,v,b,c,rfl⟩,_,d⟩
      exact ⟨h,x,u,y,v,b,c,d⟩
    · rintro ⟨h,x,u,y,v,b,c,d⟩
      exact ⟨_,⟨h,x,u,y,v,b,c,rfl⟩,b,d⟩
  · rename_i g
    simp only [Bool.and_eq_true] at g
    exact iff_of_false (by intro d;contradiction) (fun p => g ⟨p.1,p.2.1⟩)

theorem neverDenied (r f s e a) (g : f.loss.through f.ascertained=true)
    (u : f.ascertained.through s=true) (p : f.fact=.yes) (b : f.cause=.yes) :
    let z := decideCase r f s e a
    z=.assess ∨ z=.rejectedOrder ∨ ∃ n, 0<n ∧ z=.approximate n := by
  simp only [decideCase,g,u,p,b,Bool.and_self,if_true]
  exact cannotDeny ..
theorem noInference (r f s e a b) : decideCase r f s e a=decideCase r f s e b := by
  unfold decideCase
  split
  · unfold decideClaim; rfl
  · rfl

theorem rearranged (r f s a) (h g : Hearing) (p : sameBasis h.evidence f=true)
    (q : sameBasis g.evidence f=true) (date : h.atTime=g.atTime) (verdict : h.order=g.order) :
    decideCase r f s (some h) a=decideCase r f s (some g) a := by
  have eq : valid r f s h=valid r f s g := by simp [valid,p,q,date,verdict]
  cases v : valid r f s g <;> simp [decideCase,use,Option.filter,eq,v,verdict]

theorem amended (r f s a) (h : Hearing) (p : sameBasis h.evidence f=false) :
    decideCase r f s (some h) a=decideCase r f s none a := by
  simp [decideCase,use,Option.filter,valid,p]
end Dogma.Injury.Estimate.Outage.Share
