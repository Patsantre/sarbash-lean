import Dogma.EconomicRecovery


set_option autoImplicit false
namespace Dogma.Injury.Restitution.Batch

def other (f : File) (b : Bond) (e : Item Delivery) :=
  e.time.through f.cut && (channels f b).any (fun r =>
    r.title.direct e && r.reason == .independent r.title.source .yes)

def Elsewhere (f : File) (b : Bond) (e : Item Delivery) :=
  e.time.through f.cut = true ∧ ∃ r ∈ channels f b,
    Qualifies r.title e ∧ r.reason = .independent r.title.source .yes

theorem other_iff (f b e) : other f b e = true ↔ Elsewhere f b e := by
  simp [other,Elsewhere,List.any_eq_true,direct_iff]



def Exactly (a b c : Prop) :=
  (a ∧ ¬b ∧ ¬c) ∨ (¬a ∧ b ∧ ¬c) ∨ (¬a ∧ ¬b ∧ c)

def one (a b c : Bool) :=
  (a && !b && !c) || (!a && b && !c) || (!a && !b && c)

theorem one_iff (a b c) : one a b c = true ↔ Exactly (a=true) (b=true) (c=true) := by
  cases a <;> cases b <;> cases c <;> simp [one,Exactly]

def independent (f g : File) (b c : Bond) (e : Item Delivery) :=
  other f b e || other g c e

def keys (f g : File) (b c : Bond) :=
  (channels f b ++ channels g c).map (fun r => r.title.key)

def Together (f g : File) (b c : Bond) :=
  f.impact.loss.id ≠ g.impact.loss.id ∧ f.cut = g.cut ∧ f.known = g.known ∧
  f.entries = g.entries ∧ b.deal = c.deal ∧ b.debtor = c.debtor ∧
  b.creditor = c.creditor ∧ b.object = c.object ∧ Many.Distinct (keys f g b c) ∧
  ∀ e ∈ f.entries, Exactly (Receives f b e) (Receives g c e)
    (Elsewhere f b e ∨ Elsewhere g c e)

def joint (f g : File) (b c : Bond) :=
  f.impact.loss.id != g.impact.loss.id && f.cut == g.cut && f.known == g.known &&
  decide (f.entries = g.entries) && b.deal == c.deal && b.debtor == c.debtor &&
  b.creditor == c.creditor && b.object == c.object && Many.distinct (keys f g b c) &&
  f.entries.all (fun e => one (accepted f b e) (accepted g c e) (independent f g b c e))

theorem joint_iff (f g b c) : joint f g b c = true ↔ Together f g b c := by
  simp only [joint,Together,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,
    Many.distinct_iff,List.all_eq_true,one_iff,accepted_iff,independent,
    Bool.or_eq_true,other_iff,and_assoc]

def inspect (v : Reading) (f g : File) : Option (Account × Account) := do
  let (b,i) ← accounts v f
  let (c,j) ← accounts v g
  if joint f g b c then some (settle b.units i,settle c.units j) else none

def Fits (v : Reading) (f g : File) (b c : Bond) (a d : Account) :=
  Accounted v f b ∧ Accounted v g c ∧ Together f g b c ∧
  Balances b.units (volumeOf f b) a ∧ Balances c.units (volumeOf g c) d

theorem inspect_iff (v f g a d) :
    inspect v f g = some (a,d) ↔ ∃ b c, Fits v f g b c a d := by
  have pairs (P : Bond × Nat → Prop) : (∃ q, P q) ↔ ∃ b n, P (b,n) :=
    ⟨fun ⟨⟨b,n⟩,k⟩ => ⟨b,n,k⟩, fun ⟨b,n,k⟩ => ⟨(b,n),k⟩⟩
  simp only [inspect,bind,Option.bind_eq_some,Defects.if_result,
    Option.some.injEq,Prod.mk.injEq,pairs,accounts_iff,joint_iff,settle_iff,Fits]
  constructor
  · rintro ⟨b,_,⟨l,rfl⟩,c,_,⟨r,rfl⟩,w,u,z⟩
    exact ⟨b,c,l,r,w,u,z⟩
  · rintro ⟨b,c,l,r,w,u,z⟩
    exact ⟨b,_,⟨l,rfl⟩,c,_,⟨r,rfl⟩,w,u,z⟩

theorem retained {v f g a d} (h : inspect v f g = some (a,d)) :
    review v f = some a ∧ review v g = some d := by
  obtain ⟨b,c,l,r,_,u,z⟩ := (inspect_iff ..).mp h
  exact ⟨(review_iff ..).mpr ⟨b,l,u⟩,(review_iff ..).mpr ⟨c,r,z⟩⟩

theorem no_reuse {v f g b c a d} (h : Fits v f g b c a d)
    {e u} (he : e ∈ f.entries) (hu : u ∈ g.entries)
    (l : Receives f b e) (r : Receives g c u) : e.uid ≠ u.uid := by
  obtain ⟨p,_,⟨_,_,_,same,_,_,_,_,_,all⟩,_⟩ := h
  intro id
  rw [← same] at hu
  have eq := (once p).2 e he u hu id
  subst u
  rcases all e he with ⟨_,n,_⟩ | ⟨n,_⟩ | ⟨n,_⟩
  · exact n r
  · exact n l
  · exact n l

end Dogma.Injury.Restitution.Batch
