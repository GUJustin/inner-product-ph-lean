import InnerProduct.Main
import InnerProduct.Upper

#check @InnerProduct.ip_not_in_PHcc
#check @InnerProduct.charTable_rigid
#check @InnerProduct.walsh_rigid
#check InnerProduct.quantitative
#print InnerProduct.Quantitative
#print axioms InnerProduct.ip_not_in_PHcc
#print axioms InnerProduct.charTable_rigid
#print axioms InnerProduct.walsh_rigid
#print axioms InnerProduct.quantitative

#check @InnerProduct.walsh_upper
#check @InnerProduct.walsh_upper_prime
#print axioms InnerProduct.walsh_upper
#print axioms InnerProduct.walsh_upper_prime
#check @InnerProduct.walsh_randomize
#print axioms InnerProduct.walsh_randomize

open InnerProduct

-- The per-entry versions follow from the same conversion in either case.
#check fun (K : Type) [Field K] [DecidableEq K] (n : ℕ) (hn : 2 ≤ n) =>
  walsh_randomize (walsh_upper K n hn)
#check fun (K : Type) [Field K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (n : ℕ) (hn : 2 ≤ n) => walsh_randomize (walsh_upper_prime K p n hn)
