import Dogma.InnerRouteTests
set_option maxRecDepth 42000
set_option maxHeartbeats 12000000
set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.InnerRoute.Examples


theorem beforePayment :
    readCase {courier with grants:=courier.grants++courier.grants} = some ⟨false,true,false,100⟩ ∧
    readCase {courier with cut:=⟨14,1⟩}= none ∧
    readCase {courier with cut:=⟨14,2⟩}= some ⟨false,true,false,100⟩ ∧
    readCase {courier with grants:=[],cut:=⟨14,2⟩}= some ⟨false,true,false,0⟩ := by decide
end Dogma.Guarantee.Recourse.InnerRoute.Examples
