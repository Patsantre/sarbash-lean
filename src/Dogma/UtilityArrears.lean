import Dogma.UtilityProtection


set_option autoImplicit false
namespace Dogma.Exchange.Restriction.Supply.Arrears

def cost (x : Order) := volume x.pair.first x.today x.entries
def supplied (x : Order) := volume x.pair.second x.today x.entries

def linked (x : Order) :=
  let p := x.pair
  x.complete && x.meter.agreement == p.first.deal && x.meter.price == p.first.key &&
  x.meter.performance == p.second.key && p.second.object == Object.service x.meter.supply &&
  (match p.first.object with | .money _ => true | _ => false) &&
  p.first.conduct == Mode.doAct && p.second.conduct == Mode.doAct &&
  x.meter.site == x.site.asset && x.site.owner == p.first.debtor &&
  x.site.use != Function.shop && pair p && Trace.ordered x.entries &&
  x.due.earlier x.today && decide (cost x < p.first.units) && decide (supplied x < p.second.units)

def Connected (x : Order) :=
  x.complete = true ∧ x.meter.agreement = x.pair.first.deal ∧ x.meter.price = x.pair.first.key ∧
  x.meter.performance = x.pair.second.key ∧ x.pair.second.object = .service x.meter.supply ∧
  (∃ u, x.pair.first.object = .money u) ∧ x.pair.first.conduct = .doAct ∧
  x.pair.second.conduct = .doAct ∧ x.meter.site = x.site.asset ∧
  x.site.owner = x.pair.first.debtor ∧ x.site.use ≠ .shop ∧ Linked x.pair ∧
  Trace.Admissible x.entries ∧ x.due.earlier x.today = true

def Basis (x : Order) (m n : Nat) :=
  Connected x ∧ 0 < m ∧ 0 < n ∧
    ∃ u v, Received x.pair.first x.today x.entries u ∧ Received x.pair.second x.today x.entries v ∧
    u + m = x.pair.first.units ∧ v + n = x.pair.second.units

theorem connected_iff (x) : linked x = true ↔
    Connected x ∧ cost x < x.pair.first.units ∧ supplied x < x.pair.second.units := by
  cases e : x.pair.first.object <;>
    simp [linked,Connected,e,and_assoc,pair_iff,Trace.ordered_iff]

structure Obstacle where
  overdue : Nat
  remaining : Nat
  bars : Act
  deriving Repr, DecidableEq

def quote (x : Order) (r : Rule) : Obstacle :=
  ⟨x.pair.first.units - cost x, x.pair.second.units - supplied x, selected x r⟩

def assess (x : Order) (rs : List Rule) :=
  if linked x then rs.map (quote x) else []

theorem balance (x m n) :
    Basis x m n ↔ linked x = true ∧ x.pair.first.units - cost x = m ∧
                                       x.pair.second.units - supplied x = n := by
  rw [connected_iff]
  simp only [Basis,← received_iff]
  constructor
  · rintro ⟨h,i,j,u,v,hu,hv,e,g⟩
    change cost x = u at hu
    change supplied x = v at hv
    exact ⟨⟨h,by omega,by omega⟩,by omega,by omega⟩
  · rintro ⟨⟨h,i,j⟩,e,g⟩
    exact ⟨h,by omega,by omega,cost x,supplied x,rfl,rfl,by omega,by omega⟩

theorem both (x rs m n b) : Obstacle.mk m n b ∈ assess x rs ↔
    Basis x m n ∧ ∃ r ∈ rs, selected x r = b := by
  rw [balance]
  unfold assess
  split
  next h =>
    simp only [List.mem_map,quote,Obstacle.mk.injEq]
    constructor
    · rintro ⟨r,i,j,k,p⟩
      exact ⟨⟨h,j,k⟩,r,i,p⟩
    · rintro ⟨⟨_,j,k⟩,r,i,p⟩
      exact ⟨r,i,j,k,p⟩
  next h => simp [h]

def overTime (x : Order) (u v : Moment) (rs : List Rule) :=
  rs.bind fun r => (assess {x with today:=u} [r]).bind fun a =>
                     (assess {x with today:=v} [r]).map fun b => (a,b)

theorem oneRule (x u v rs a b) : (a,b) ∈ overTime x u v rs ↔
    ∃ r ∈ rs, a ∈ assess {x with today:=u} [r] ∧ b ∈ assess {x with today:=v} [r] := by
  simp only [overTime,Joint.collect,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨r,i,p,j,q,k,rfl,rfl⟩
    exact ⟨r,i,j,k⟩
  · rintro ⟨r,i,j,k⟩
    exact ⟨r,i,a,j,b,k,rfl,rfl⟩

theorem old (x : Order) (rs) (h : Episode x) :
    (assess x rs).map (fun z => Restriction.answer z.bars) = options x rs := by
  have e := (episode_iff ..).mpr h
  obtain ⟨a,b,c,d,i,k,l,m,n,f,g,p,q,r,s,t,u,v⟩ := h
  have y : Connected x := ⟨a,b,c,d,i,k,l,m,n,f,g,p,q,v⟩
  have noCash : cost x = 0 := (received_iff ..).mpr u
  have noSupply : supplied x = 0 := (received_iff ..).mpr t
  have j := (connected_iff ..).mpr ⟨y,noCash.symm ▸ r,noSupply.symm ▸ s⟩
  simp only [assess,j,if_true,List.map_map,options,e]
  apply congrArg (fun w => rs.map w)
  funext rule
  simp [quote,Restriction.both,result x rule ((episode_iff ..).mp e)]
end Dogma.Exchange.Restriction.Supply.Arrears
