# TRLC Tutorial (References and Extensions)

This is part of the [TRLC Tutorial](TUTORIAL.md).

## References

It is often important to link requirements to each other. TRLC allows
you to do this as well:

```
type Requirement {
  description           String
  derived_from optional Requirement
}
```

When declaring a requirement you can then mention another requirement
by name:

```
Requirement top_level {
   description = "This is my top-level system requirement"
}

Requirement potato {
   description  = "This is a software requirement"
   derived_from = top_level
}
```

## Making use of types

In the above example, there is no real way of telling what a top-level
requirement is, other than context. You could improve the situation
like this:

```
type System_Requirement {
  description String
}

type Requirement {
  description  String
  derived_from System_Requirement
}
```

There are several advantages here:

* You can immediately tell what a top-level requirement is.
* The `derived_from` link is no longer optional. Previously a
  requirement with a null `derived_from` link could either be a
  top-level requirement, or a mistake.

However it is annoying that we had to copy a portion of the
requirement type. Here it is not so bad, but if there is many more
attributes then this duplicate maintenance is a recipe for disaster.

## Extending types

TRLC allows you to avoid this maintenance issues through type
extensions:

```
type Base_Requirement {
  description String
}

type System_Requirement extends Base_Requirement {
}

type Requirement extends Base_Requirement {
  derived_from System_Requirement
}
```

This is the same as above, but if we want to add e.g. an integrity
level to all these requirements then we only have to update
`Base_Requirement` instead of duplicating the change.

Another advantage is that if a reference asks for a
`Base_Requirement`, then it is possible to specify either a
`Requirement` or a `System_Requirement`. With the previous solution of
copying the type this was not possible.

## Union types

Sometimes extending from a common base type is not possible. That´s why TRLC implements *union types* for record attributes. Instead of specifying a single type, you can list more record types, or a previously declared tuple type:

```
type System_Requirement {
  description String
}

type Codebeamer_Requirement {
  title String
}

type Software_Requirement {
  description  String
  derived_from [System_Requirement, Codebeamer_Requirement]
}
```

The `derived_from` attribute now accepts a reference to either a
`System_Requirement` or a `Codebeamer_Requirement`. Subclasses of
any listed type are also accepted.

A union may also combine a tuple value with record references:

```
tuple Requirement_Id {
  item    Integer
  separator @
  version Integer
}

type Requirement_Link {
  target [Requirement_Id, System_Requirement]
}
```

The `target` field accepts either a tuple value such as `42@1` or a
reference to a `System_Requirement` object. Tuple types must be declared
before the union that uses them; record forward references are unchanged.

You can also use cross-package types in union type declarations:

```
type Software_Requirement {
  description  String
  parent optional [Base.System_Requirement, Codebeamer.Requirement]
}
```

A union type may also be used with `optional`, and with arrays:

```
  parents optional [System_Requirement, Codebeamer_Requirement] [0..*]
```

Note: field access (e.g. `derived_from.description`) is supported on
union-typed attributes when the accessed field exists in at least one
member type with a consistent type. If the field exists in only
some members, accessing it returns `null` for instances of the
remaining types. You can also check for null and compare references
for equality.

## Additional rules

Type extensions can only be used to add fields. There is no way of
removing a field.

In TRLC most things need to be declared before they can be
used. Record references are an exception to this, you can reference a
requirement that is written later in the file (or even a different
file). This allows you to have circular links if you want. Of course,
it does need to resolve eventually, and the tooling will emit an error
if it is not the case.

Finally note that a reference is always a reference. You cannot
specify an entirely new record "inline". We plan to support something
like this in a future release, but it will be distinct from records.

For grouping packages into a hierarchy (`com.bigcorp.safety`) and
importing whole subtrees at once, see
[Subpackages](TUTORIAL-PACKAGE.md#subpackages).

## In-line references

It is also possible to refer to other TRLC records directly in
text. For this you need to use the `Markup_String` type instead of
`String`.

```
type Requirement {
  description           Markup_String
  derived_from optional Requirement
}

type Constant {
  value Integer
}
```

You can then name any other TRLC record inside a comma-separated list
enclosed in `[[` and `]]`.

```
Requirement potato {
   description  = '''
      The car shall have [[wheel_count]] wheels. Related information
	  can be found in [[Definition.Wheel, Definition.Car]].
   '''
}

Constant wheel_count {
   value = 3
}
```

The advantage of using `Markup_String` is that such references are
checked like any other.

## Tokens

The builtin type `Token` is a single word that is written without
quotes. It is useful for identifiers, versions and similar values that
should not be quoted.

```
type Requirement {
  description  String
  external_id  Token
  labels       optional Token [0 .. *]
}
```

```
Requirement potato {
   description = "The car shall have wheels."
   external_id = REQ-123
   labels      = [safety, 1.2.3-rc1, pkg::name]
}
```

A token cannot contain whitespace, commas, quotes or brackets, and
`null` is not a valid token. It ends at the first such character, or at
a comment (`//` or `/*`). Quoted text is never a token.

In checks a `Token` behaves like a `String`, so all builtin functions
and operators for strings can be used. Concatenating tokens with `+`
gives a `String`.

A `Token` can be used in an array and in a union type, but not in a
tuple. A union may contain both record types and `Token`. In that union,
a value written using record-reference syntax is treated as a record
reference; other token spellings are treated as tokens. This means a
plain identifier-shaped token cannot be distinguished from a record
reference there. For example, an external ID such as
`SampleType.Record@1` is unambiguously a token because of `@1`.

A union containing `Token` cannot also contain a tuple type with
separators. A tuple without separators may be included; its parenthesized
syntax distinguishes it from a token.
