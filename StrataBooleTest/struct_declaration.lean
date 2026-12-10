/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataBoole.MetaVerifier

private def structSeed : StrataDDM.Program :=
#strata
program Boole;

// --struct declaration lowers to `datatype Point () {MKPoint(x : int, y : int)}`
// -- (with creation but not registration of `Point..isMkPoint(p)` and `Point..x(p)`, `Point..y(p)`)
struct Point { x: int, y: int };

procedure struct_declaration_seed () returns (r: Point)
{
  // -- struct literal lowers to `MkPoint(2, 3)`
  r := new Point{x: 2, y: 3};

  assert r matches MkPoint(x: int, y: int) && x == 2 && y == 3;

  // --field selectors lowers to `Point..x(r)`
  assert r->x<int> == 2;
  assert r->y<int> == 3;

  // --field update lowers to `MkPoint(5, Point..y(r))`
  r := r->(x := 5);
  assert r->y<int> == 3;
};
#end

/--
info:
Obligation: assert_0_545
Property: assert
Result: ✅ pass

Obligation: assert_1_657
Property: assert
Result: ✅ pass

Obligation: assert_2_682
Property: assert
Result: ✅ pass

Obligation: assert_3_784
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" structSeed (options := .quiet)
