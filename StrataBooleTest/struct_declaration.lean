/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataBoole.MetaVerifier

private def structSeed : StrataDDM.Program :=
#strata
program Boole;

// -- struct declaration `struct Point {x : int, y : int}` lowers to `datatype Point {MkPoint(x : int, y : int)}`
// -- (with creation but not registration of `Point..isMkPoint(p)` and `Point..x(p)`, `Point..y(p)`)

struct Point (T : Type) { x : T, y : T }; // -- lowers to parametrized `datatype Point (T : Type) {MkPoint(x : T, y : T)}`

procedure struct_declaration_seed () returns (r: Point int)
{
  // -- struct literal lowers to `MkPoint(2, 3)`
  r := new Point(int) {x: 2, y: 3};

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
Obligation: assert_0_678
Property: assert
Result: ✅ pass

Obligation: assert_1_790
Property: assert
Result: ✅ pass

Obligation: assert_2_815
Property: assert
Result: ✅ pass

Obligation: assert_3_917
Property: assert
Result: ✅ pass
-/
#guard_msgs in
#eval Strata.Boole.verify "cvc5" structSeed (options := .quiet)
