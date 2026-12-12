import Signed.Product

noncomputable section
open MvPolynomial Finset
namespace Signed

noncomputable def lin {n : ℕ} (ε : Fin n → Bool) : Poly n := ∑ i, if ε i then X i else -X i

end Signed
