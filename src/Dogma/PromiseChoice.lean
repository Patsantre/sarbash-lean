import Dogma.PromisedAccess
import Dogma.PublicPrice




set_option autoImplicit false
namespace Dogma.Personal.Routes.Choice
open Promise Secondary Secondary.Means
open Obligations.Surety (Formation)

structure Packet where
  debt : DebtBalance
  due : Moment
  cut : Moment
  prior : Option History
  means : Option Snapshot




def choose (f : Formation) (agreed special : Bool) :=
  if special then Source.statute else if contract f && agreed then .pact else .regular

def selected (c : Cover) (s : Source) :=
  {c with guaranty:={c.guaranty with route:=mode s}}

def bill (o : PublicOrder) (f : File) : DebtBalance :=
  ⟨f,f.debt,o.purchase.currency,f.debt.units,.principal⟩

def dueNow (s : Source) (v : Reading) (c : Cover) (k : Packet) : Option Nat := do
  let u ← recover c k.debt k.cut
  if s=.regular then some u.qty
  else
    match k.prior with
    | none => some 0
    | some h => (filed s v (selected c s) k.debt k.due k.cut h k.means).map Assessment.maySeek




def unassigned (k : Packet) (u : Key) :=
  k.prior.all fun h => h.request.uid != u &&
    h.answer.all fun a => a.uid != u && a.uid != h.request.uid

theorem unassigned_iff (k u) : unassigned k u=true ↔
    ∀ h, k.prior=some h → h.request.uid≠u ∧
      ∀ a, h.answer=some a → a.uid≠u ∧ a.uid≠h.request.uid := by
  cases p : k.prior with
  | none => simp [unassigned,p,Option.all]
  | some z => cases y : z.answer <;> simp [unassigned,p,y,Option.all]

def legal (o : PublicOrder) (id : Key) (k : Packet) (v : Reading) (special : Evidence) :=
  let x := k.debt
  let c := PublicPrice.cover o id
  if unassigned k o.purchase.origin && x.principal==x.file.debt && x.component==.principal && x.currency==o.purchase.currency &&
    x.due==x.file.debt.units && id != x.file.debt.key && x.file.defaultAt==some k.due &&
    (PublicPrice.run o id x.file k.cut []).isSome then
    some (special.options.map fun b =>
      let s := choose c.guaranty.formation false b
      (s,dueNow s v c k))
  else none

def written (c : Cover) (k : Packet) (v : Reading) (special : Evidence) :=
  let i := c.guaranty
  if contract i.formation && i.route != .agreedOrder && k.debt.file.defaultAt==some k.due &&
    i.id != k.debt.file.debt.key && i.id != k.debt.principal.key then
    some (special.options.map fun b =>
      let s := choose i.formation (i.route==.subsidiary) b
      (s,dueNow s v c k))
  else none

theorem priority (f a b) :
    (choose f a b=.statute ↔ b=true) ∧
    (choose f a b=.pact ↔ b=false ∧ contract f=true ∧ a=true) ∧
    (choose f a b=.regular ↔ b=false ∧ (contract f=false ∨ a=false)) := by
  cases a <;> cases b <;> cases k : contract f <;> simp [choose,k]

theorem statutory (o id k v e xs s n) (h : legal o id k v e=some xs) :
    (s,n) ∈ xs ↔
    ((s=.regular ∧ e.allows false=true) ∨ (s=.statute ∧ e.allows true=true)) ∧
      dueNow s v (PublicPrice.cover o id) k=n := by
  simp only [legal] at h
  split at h <;> try contradiction
  injection h with h
  subst xs
  rw [List.mem_map]
  constructor
  · rintro ⟨b,y,q⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
    rw [Evidence.option_iff] at y
    cases b
    · exact ⟨Or.inl ⟨rfl,y⟩,rfl⟩
    · exact ⟨Or.inr ⟨rfl,y⟩,rfl⟩
  rintro ⟨(⟨rfl,g⟩|⟨rfl,g⟩),rfl⟩
  · exact ⟨false,(Evidence.option_iff ..).mpr g,rfl⟩
  exact ⟨true,(Evidence.option_iff ..).mpr g,rfl⟩

theorem agreement (c k v e xs src n) (h : written c k v e=some xs) :
    (src,n) ∈ xs ↔ contract c.guaranty.formation=true ∧
      (∃ b, e.allows b=true ∧
        (src=.statute ∧ b=true ∨ src=.pact ∧ b=false ∧ c.guaranty.route=.subsidiary ∨
          src=.regular ∧ b=false ∧ c.guaranty.route=.solidary)) ∧
      dueNow src v c k=n := by
  simp only [written] at h
  split at h <;> try contradiction
  rename_i j
  simp only [Bool.and_eq_true,bne_iff_ne] at j
  injection h with h
  subst xs
  have diff := j.1.1.1.2
  have ok := j.1.1.1.1
  rw [List.mem_map]
  have opts (p : Bool → Prop) : (∃ x, p x) ↔ p false ∨ p true :=
    ⟨by rintro ⟨_|_,u⟩;exact Or.inl u;exact Or.inr u,
      by rintro (u|u);exact ⟨false,u⟩;exact ⟨true,u⟩⟩
  cases r : c.guaranty.route <;> cases src <;>
    simp [opts,choose,ok,Evidence.option_iff,r] at diff ⊢

theorem separate (c k v e xs) (h : written c k v e=some xs) :
    c.guaranty.id≠k.debt.file.debt.key ∧ c.guaranty.id≠k.debt.principal.key := by
  simp only [written] at h
  split at h <;> try contradiction
  rename_i g
  simp only [Bool.and_eq_true,bne_iff_ne] at g
  exact ⟨g.1.2,g.2⟩

theorem parties (o id k v e xs) (h : legal o id k v e=some xs) :
    o.secures k.debt.file.debt=some o.authority ∧
    k.debt.file.born=o.purchase.concluded ∧ k.debt.file.defaultAt=some k.due ∧
    k.debt.due=o.purchase.price ∧ Founded (PublicPrice.cover o id).guaranty := by
  simp only [legal] at h
  split at h <;> try contradiction
  rename_i m
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isSome_iff_exists,and_assoc] at m
  obtain ⟨_,_,_,_,a,_,u,z,j⟩ := m
  obtain ⟨⟨p,g,_⟩,_⟩ := (PublicPrice.run_iff ..).mp j
  obtain ⟨_,d,_,_,_,_,r,_⟩ := (price ..).mp p
  have a1 := a
  change k.debt.due=k.debt.file.debt.units at a1
  rw [r] at a1
  simp [distinct,and_assoc] at d
  exact ⟨p,g,u,a1,d.1,d.2.1,d.2.2,Or.inr rfl,Or.inl ⟨o.purchase.priceKey,rfl⟩⟩

theorem purchaseKeys (o id k v e xs) (h : legal o id k v e=some xs) :
    unassigned k o.purchase.origin=true := by
  simp only [legal] at h
  split at h <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true,and_assoc] at ok
  exact ok.1

theorem first (v c k n) : dueNow .regular v c k=some n ↔
    ∃ u, recover c k.debt k.cut=some u ∧ u.qty=n := by
  simp [dueNow,Option.bind_eq_some]

theorem second (s v c k n) (a : s≠.regular) :
    dueNow s v c k=some n ↔ (∃ u, recover c k.debt k.cut=some u) ∧
      ((k.prior=none ∧ n=0) ∨ (∃ h z, k.prior=some h ∧
        filed s v (selected c s) k.debt k.due k.cut h k.means=some z ∧ z.maySeek=n)) := by
  cases b : k.prior <;> simp [dueNow,a,b,Option.bind_eq_some,Option.map_eq_some',eq_comm (a:=n)]
end Dogma.Personal.Routes.Choice
