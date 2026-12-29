import Dogma.MercyFamily


set_option autoImplicit false
namespace Dogma.Mercy.Family

structure Finding where
  wishes : Bool
  allowed : Bool
  freed : Nat
  donation : Bool
  deriving DecidableEq, Repr

def pact (f : Story) (x a : Bool) : Pact :=
  {f.p with purpose:=⟨x,f.p.purpose.expectsBenefit,a⟩}

def outcome (f : Story) (x a : Bool) :=
  let n := amount .contract (pact f x a) f.b f.cut f.outsiders
  Finding.mk x a n (x && decide (0<n))

def findings (m : Mode) (f : Story) :=
  (motive m f).options.bind fun x => f.permission.options.map (outcome f x)

def Permitted (f : Story) (x a : Bool) :=
  Agreement .contract (pact f x a) f.b f.cut f.outsiders

def Sum (f : Story) (x a : Bool) (n : Nat) :=
  (Permitted f x a ∧ n≤f.p.remission ∧ n≤f.b.units ∧
     (n=f.p.remission ∨ n=f.b.units)) ∨
    (¬Permitted f x a ∧ n=0)

theorem total (f x a n) :
    amount .contract (pact f x a) f.b f.cut f.outsiders=n ↔ Sum f x a n := by
  unfold Sum Permitted amount
  rw [←agreement]
  cases h : agrees .contract (pact f x a) f.b f.cut f.outsiders <;>
    simp only [h,pact] <;> simp <;> omega

theorem exact (m f x a n d) : Finding.mk x a n d ∈ findings m f ↔
    Supports m f x ∧ f.permission.allows a=true ∧ Sum f x a n ∧
      (d=true ↔ x=true ∧ 0<n) := by
  simp only [findings,Joint.collect,List.mem_map,Evidence.option_iff,support,outcome,
    Finding.mk.injEq]
  constructor
  · rintro ⟨u,p,b,q,rfl,rfl,rfl,rfl⟩
    exact ⟨p,q,(total ..).mp rfl,by simp⟩
  · rintro ⟨p,q,t,r⟩
    refine ⟨x,p,a,q,rfl,rfl,(total ..).mpr t,?_⟩
    rw [(total ..).mpr t]
    cases d <;> cases x <;> simp_all

theorem delivered {m f x a n} (o : Finding.mk x a n true ∈ findings m f) :
    x=true ∧ a=true ∧ f.p.debtorYes=true ∧ f.p.creditorYes=true ∧
    f.p.toDebtor=f.b.debtor ∧ f.p.byCreditor=f.b.creditor ∧ 0<n := by
  obtain ⟨_,_,s,h⟩ := (exact ..).mp o
  obtain ⟨rfl,p⟩ := h.mp rfl
  rcases s with ⟨u,_⟩|⟨_,e⟩
  · obtain ⟨_,_,c,d,_,e,b,_,_,_,k,_⟩ := u
    exact ⟨rfl,k.resolve_left (by simp [pact]),b.resolve_left (by decide),e,d,c,p⟩
  · omega

theorem impossible (m f) : findings m f=[] ↔
    f.directPurpose=.conflict ∨ f.permission=.conflict := by
  simp only [findings,motive]
  split
  · rename_i h
    rw [h.2.2]
    cases f.permission <;> simp [Evidence.options,Evidence.allows,List.bind,List.join]
  · cases f.directPurpose <;> cases f.permission <;> simp [Evidence.options,Evidence.allows,List.bind,List.join]

theorem narrower (f y) :
    y ∈ findings .asTold f → y ∈ findings .testimony f := by
  obtain ⟨x,a,n,d⟩ := y
  rw [exact,exact]
  exact fun ⟨⟨k,_⟩,r⟩ => ⟨⟨k,by simp⟩,r⟩
end Dogma.Mercy.Family
