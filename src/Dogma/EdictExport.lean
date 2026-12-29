import Dogma.EdictPortions
set_option autoImplicit false
namespace Dogma.Edict.Export

def day (n : Nat) : Moment := ⟨n,0⟩
def goods : Bond := ⟨7,17,3,.agreement,3,4,.doAct,.thing 6,10⟩
def order : Order :=
  ⟨40,⟨.state,81,82⟩,goods,⟨2,6⟩,day 7,day 10,true,5,6,false⟩
def shipment (d a b : Nat) : Item Shipment :=
  ⟨d,17,day d,⟨7,3,4,.thing 6,⟨a,b⟩⟩⟩
def dispatches := [shipment 8 0 2,shipment 12 6 9,shipment 17 2 4]
def route : Way := ⟨⟨7,17,4,3,.thing 6,true,true,90⟩,5,6,true⟩
def via : Way := {route with area:=7,action:={route.action with cost:=400}}
def alternative (yes : Bool) := if yes then [route,via] else [route]
def complaint : Trigger := ⟨.omission,3,40,day 5,true,true⟩
def motive (defect : Bool) : List Trigger := if defect then [complaint] else []
def instrument (req blocks : Bool) :=
  {order with binding:=req,regulated:=if blocks then 6 else 9}
def early (v req blocks wrong : Bool) (t : Moment) :=
  ongoing .inForce .debtor goods (instrument req blocks) (alternative v) (motive wrong) t
def prior (t : Moment) := Trace.snapshot dispatches goods.deal t
def what (d : Nat) (n : Moment → Status) (copies : Nat) :=
  let c := day d
  let es := prior c
  let restrictions := fun k => List.replicate copies (Effect.mk order.scope (n k))
  if acceptable goods (day 9) restrictions es then
    let a := calendar goods (day 9) es
    let ps := restrictions c
    some (n c,amount a c ps Status.legal,amount a c ps Status.canShip)
  else none

def abroad (d : Nat) (v r p : Bool) :=
  (what d (early v r p false) 2).map fun z =>
    [(z.1== .unaffected).toNat,z.2.1,z.2.2]

def liability (known : Nat) (fault : Bool) :=
  let xs := if known<14 then [false,true] else [fault]
  xs.filterMap fun x =>
    (what 12 (early false true true x) 1).map fun z =>
    [(decide (known<14)).toNat,(z.1== .retained).toNat,z.2.1,z.2.2]

theorem old267 (v r p : Bool) :
    abroad 9 v r p=some [1,8,8] ∧
    abroad 10 v r p=some (if r && p && !v then [0,4,4] else [1,8,8]) ∧
    abroad 12 v r p=some (if r && p && !v then [0,1,1] else [1,5,5]) := by
  cases v <;> cases r <;> cases p <;> exact ⟨rfl,rfl,rfl⟩

theorem old268 (s : Nat) (x : Bool) :
    liability s x =
      if s<14 then [[1,0,1,1],[1,1,5,1]] else if x then [[0,1,5,1]] else [[0,0,1,1]] := by
  by_cases h : s<14 <;> cases x <;> simp only [liability,h,if_true,if_false,decide_True,decide_False] <;> rfl

def stage (g : Order) (ys : List Way) (reasons : List Trigger) (v := Force.inForce)
    (a := Author.debtor) :=
  ongoing v a goods g ys reasons (day 11)
def disputed := {order with challenged:=true}
def sample (n : Nat) (xs : List Effect) :=
  let c := calendar {goods with units:=n} (day 9) []
  (amount c (day 11) xs Status.legal,amount c (day 11) xs Status.canShip)
def band (n id low high : Nat) (contested : Bool) (why : List Trigger) :=
  let b := {goods with units:=n}
  let g := {order with target:=b,id:=id,scope:=⟨low,high⟩,challenged:=contested}
  Effect.mk g.scope (ongoing .inForce .debtor b g [route] why (day 11))
def short := band 6 41 2 4 true []
def long := band 6 40 3 6 false [complaint]

theorem challenge3774 :
    stage disputed [route] []=.ceased ∧ stage disputed [route] [] .waitForCourt=.unaffected ∧
    stage {order with fromWho:=⟨.municipality,11,10⟩} [route] []=.ceased ∧
    stage {order with fromWho:=⟨.privateActor,11,10⟩} [route] []=.unaffected ∧
    stage order [route,via] []=.unaffected ∧
    stage order [route,{via with promised:=false}] []=.ceased ∧
    stage order [{route with action:={route.action with possible:=false}}] []=.unaffected ∧
    sample 6 [short]=(4,4) ∧ sample 6 [short,short]=(4,4) ∧
    sample 6 [short,long]=(4,2) ∧ sample 6 [long,short,long]=(4,2) ∧
    sample 100 [band 100 42 0 60 false []]=(40,40) := by
  repeat' first | apply And.intro | rfl

def alien := {complaint with person:=22}
theorem debtor3795 :
    stage order [route] [complaint]=.retained ∧ stage order [route] [alien]=.ceased ∧
    stage order [route] [alien] .inForce .anyone=.retained ∧
    stage order [route] [{complaint with concerns:=41}]=.ceased ∧
    stage order [route] [{complaint with conduct:=.act}]=.retained ∧
    stage order [route] [{complaint with causedIssuance:=false}]=.ceased ∧
    stage order [route] [{complaint with date:=day 8}]=.ceased ∧
    stage order [route,via] [complaint]=.unaffected ∧
    acceptable {goods with units:=6} (day 9) (fun _ => [short]) [shipment 12 3 4]=false ∧
    acceptable {goods with units:=6} (day 9) (fun _ => [long]) [shipment 12 3 4]=false ∧
    acceptable goods (day 9) (fun _ => []) [shipment 8 0 2,shipment 12 1 3]=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Edict.Export
