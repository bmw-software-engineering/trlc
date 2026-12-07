# User guide: TRLC static analyser and linter

## Purpose

The TRLC static analyser and linter can be used to find misleading or
problematic types and user defined checks. It is recommended to use
it.

## Usage

The linter is enabled by default, so running `trlc filename.rsl` will
also run the linter. The static analyser can be enabled with the
`--verify` option, i.e: `trlc --verify filename.rsl`.

## Checks

### Linter checks

#### clarify_final

Final is a type attribute that is inherited. However for readability
it is a good idea to explicitly state it again.

```trlc
package Clarify_Final

final type T {
  x Integer
}

type Q extends T {
}
```

Generates this message:

```plain
type Q extends T {
     ^ clarify_final.rsl:7: issue: consider clarifying that this record is final [clarify_final]
     | Parent record Clarify_Final.T is final, making this record
     | also final. Marking it explicitly as final
     | clarifies this to casual readers.
```

#### unary_minus_precedence

A curiosity of the TRLC expression grammar (which strongly derives
from the Ada grammar, which shares this particularity) is that unary
minus followed by a stronger binding operator doesn't have the
precedence you think it does. For example:

```trlc
package Unary_Minus_Precedence

type T {
  x Integer
}

checks T {
  -x / 3 < 0, "non-obvious meaning"

  (-x) / 3 < 0, "clear meaning"

  -(x / 3) < 0, "clear meaning"
}
```

Will generate the following message:

```plain
-x / 3 < 0, "non-obvious meaning"
^ unary_minus_precedence.rsl:8: issue: expression means -(x / 3), place explicit brackets to clarify intent [unary_minus_precedence]
```

#### abstract_leaf_types

Abstract types that are never extended can't be used. Most likely they
are remnants of some refactoring.

```trlc
package Abstract_Leaf_Types

abstract type T {
  description String
}
```

Will generate:

```plain
abstract type T {
              ^ abstract_leaf_types.rsl:3: issue: abstract type T does not have any extensions [abstract_leaf_types]
```

#### deprecated_feature

Some features in TRLC can be deprecated as the language
evolves. Features that are scheduled to be removed for version 3.0.0
are flagged by the linter. The linter can notify you when you're using
such a construct, and how it should be done in the future.

Currently there are no deprecated features in TRLC.

#### separator_based_literal_ambiguity

Tuple types with their custom separators offer a lot of potential for
convenient syntax. There is however a specific combination that is
problematic:

```trlc
package Separator_Based_Literal_Ambiguity

tuple T {
  value_1 Integer
  separator x
  value_2 optional Integer
}

type Q {
  value T
}
```

Consider possible assignments to `value`:
* `0` (tuple where value_1 = integer 0)
* `0x0` (tuple where value_1 = hex integer 0x0, but value_2 is null)
* `0 x 0` (tuple where value_1 = integer 0, and value_2 is integer 0)

This is only the case of literal separators `x` and `b`, and only when
they follow an integer or decimal type. The linter generates a message
in this case:

```plain
separator x
          ^ separator_based_literal_ambiguity.rsl:5: issue: x separator after integer component creates ambiguities [separator_based_literal_ambiguity]
          | For example 0x100 would be a base 16 literal
          | instead of the tuple segment 0 x 100.
```

#### impossible_array_types

Some arrays bounds produce arrays that could never be written. For
example:

```trlc
package Impossible_Array_Types

type T {
  x Integer [10 .. 3]
  y Integer [0 .. 0]
}
```

This generates:

```plain
x Integer [10 .. 3]
                 ^ impossible_array_types.rsl:4: issue: upper bound must be at least 10 [impossible_array_types]
y Integer [0 .. 0]
                ^ impossible_array_types.rsl:5: issue: this array makes no sense [impossible_array_types]
```

#### weird_array_types

Related to the check above, you could create arrays that shouldn't be
arrays.

```trlc
package Weird_Array_Types

type T {
  x Integer [1 .. 1]
  y Integer [0 .. 1]
}
```

Would produce the following messages:

```plain
x Integer [1 .. 1]
                ^ weird_array_types.rsl:4: issue: array of fixed size 1 should not be an array [weird_array_types]
                | An array with a fixed size of 1 should not
                | be an array at all.
y Integer [0 .. 1]
                ^ weird_array_types.rsl:5: issue: do not use an array with bounds [0 .. 1]; use a non-array component with a default value [weird_array_types]
                | Declare the component using the array's element type.
                | Use `optional` or `= null` when absence is meaningful, or provide a non-null default value.
                | Do not combine `optional` with an explicit default.
```

The recommendation for `[0 .. 1]` is the same whether the array has no
default, a null default, or a non-null default.

#### non_optional_recursion

Record types with a non-optional self-reference or a mutual recursion cycle
where all links are non-optional cannot be instantiated without circular
references.

```trlc
package Non_Optional_Recursion

type Requirement {
  derived_from Requirement
}

type System_Req {
  sw Sw_Req
}

type Sw_Req {
  sys System_Req
}
```

Generates:

```plain
type Requirement {
     ^^^^^^^^^^^ non_optional_recursion.rsl:3: issue: record type Requirement has a non-optional self-reference [non_optional_recursion]
                 | Component derived_from requires a non-optional reference to Requirement.
                 | Without an optional reference or an array with lower bound 0,
                 | instances of Requirement can only be created with circular references.
                 | Consider marking derived_from as optional (or using = null).
type System_Req {
     ^^^^^^^^^^ non_optional_recursion.rsl:7: issue: non-optional mutual recursion between System_Req and Sw_Req [non_optional_recursion]
                | Cycle: System_Req.sw -> Sw_Req.sys -> System_Req
                | Sw_Req is declared at non_optional_recursion.rsl:11.
                | Without an optional reference or an array with lower bound 0,
                | instances of these types can only be created with circular references.
                | Consider marking at least one component in the cycle as optional (or using = null).
```

To break the recursion, mark at least one reference in the cycle as `optional`
(or give it a `= null` default), use an array with lower bound `0`, or provide
a non-recursive alternative in a union or subtype hierarchy.

### TRLC static analyser checks

#### vcg-evaluation-of-null

Evaluating null in any context other than equality is an error. For
example:

```trlc
package Evaluation_Of_Null

type Requirement {
  description optional String
}

checks Requirement {
  len(description) >= 10, "too short"
}
```

Would generate:

```plain
len(description) >= 10, "too short"
    ^^^^^^^^^^^ evaluation_of_null.rsl:8: issue: expression could be null [vcg-evaluation-of-null]
              | example record_type triggering error:
              |   Requirement bad_potato {
              |     /* description is null */
              |   }
```

To fix this you should prefix the check with a guard, for example like
this:

```trlc
checks Requirement {
  description != null implies len(description) >= 10, "too short"
}
```

#### vcg-div-by-zero

Dividing by zero is always bad. For example:

```trlc
package Div_By_Zero

type T {
  x Integer
  y Integer
}

checks T {
  x > 2, fatal "x too small"
  y > 2, fatal "y too small"

  100 / (111 - x * y) > 0, "example"
}
```

Would generate:

```plain
100 / (111 - x * y) > 0, "example"
    ^ div_by_zero.rsl:12: issue: divisor could be 0 [vcg-div-by-zero]
    | example record_type triggering error:
    |   T bad_potato {
    |     x = 3
    |     y = 37
    |   }
```

To fix this either don't do such weird things ;) or perhaps use a
prime number instead of 111:

```trlc
checks T {
  x > 2, fatal "x too small"
  y > 2, fatal "y too small"

  100 / (113 - x * y) > 0, "example"
}
```

With that fix the static analyser doesn't complain anymore as there is
no way to get 113 by multiplying two numbers greater than 2.

#### vcg-array-index

Going out of bounds is also a classic error:

```trlc
package Array_Index

type T {
  x Integer [1 .. 10]
}

checks T {
  len(x) >= 3 implies x[3] > 0, "too small"
}
```

Would generate:

```plain
len(x) >= 3 implies x[3] > 0, "too small"
                     ^ array_index.rsl:8: issue: array index could be larger than len(x) [vcg-array-index]
                     | example record_type triggering error:
                     |   T bad_potato {
                     |     x = [1, 1, 1]
                     |   }
```

You could fix this by either remembering that arrays start at 0 (so
change to `len(x) >= 4`) or perhaps by making sure the array is always
at least 4 elements long (i.e. `x Integer [4 .. 10]`).

#### vcg-always-true

Sometimes checks are just tautologies, and so they don't really serve
any purpose.

```trlc
package Always_True

type T {
  description optional String
}

type Q extends T {
  freeze description = "potato"
}

checks Q {
  description != null, "description cannot be empty"
}
```

Would generate predictably:

```plain
description != null, "description cannot be empty"
            ^^ always_true.rsl:12: issue: expression is always true [vcg-always-true]
```

Maybe you meant to attach this check to type T instead of Q? I.e. like so:

```trlc
package Always_True_Fixed

type T {
  description optional String
}

checks T {
  description != null, "description cannot be empty"
}

type Q extends T {
  freeze description = "potato"
}
```

The static analyser does not consider this check to be always true
now, since you could have instances of just T, even though Q would
always make it true.

### Union type checks

#### union_single_type

A union type with only a single member is equivalent to a plain record
reference. The bracket syntax adds no value and may confuse readers.

```trlc
package Union_Single_Type

type TypeA {
  x Integer
}

type Requirement {
  parent [TypeA]
}
```

Generates:

```plain
  parent [TypeA]
         ^ union_single_type.rsl:9: issue: union type with a single member is equivalent to a plain record reference [union_single_type]
```

#### union_redundant_subtype

A union type that lists both a record type and one of its subtypes is
redundant: the supertype already covers all instances of the subtype,
giving a false impression of independent alternatives.

```trlc
package Union_Redundant_Subtype

type TypeA {
  x Integer
}

type TypeB extends TypeA {
  y Integer
}

type Requirement {
  parent [TypeA, TypeB]
}
```

Generates:

```plain
  parent [TypeA, TypeB]
         ^ union_redundant_subtype.rsl:13: issue: TypeB is a subtype of TypeA which is already in this union [union_redundant_subtype]
```

#### union_partial_field_access

Accessing a field on a union type that does not exist in all member
types is allowed but may return `null` at run-time. The linter warns
so that users are aware of this.

```trlc
package Union_Partial_Field

type TypeA {
  x Integer
  description String
}

type TypeB {
  x Integer
}

type Requirement {
  parent [TypeA, TypeB]
}

checks Requirement {
  parent != null and parent.description != null, "need description"
}
```

Generates:

```plain
  parent != null and parent.description != null, "need description"
                            ^^^^^^^^^^^ union_partial_field.rsl:18: issue: field description exists only in 1 of 2 members of union type [TypeA, TypeB]; accessing it on other members returns null [union_partial_field_access]
```
