# TRLC Tutorial (Basic Concepts)

This is part of the [TRLC Tutorial](TUTORIAL.md).

## Basic concepts

The intended domain of TRLC is writing requirements in the context of
large (possibly safety critical) software projects. In large
organisations you have a lot of requirements, a lot of links,
different levels and a ton of meta-data.

In TRLC there are currently two kinds of files. For the requirements
managers:

* `.rsl` files that define the global structure (e.g. what is a
  requirement) and policy (e.g. when is a requirement well-formed)

And for the software developers:

* `.trlc` files that define actual requirements

## First example

Let's get started with a really easy example. In the `model.rsl` we write:

```
package Example

type Requirement {
  description String
  critical    Boolean
}
```

Here we define a `Requirement` type that we'll later use to write our
requirements. It has two attributes: the `description` where we'll
write the requirement text and a flag `critical` to indicate if this
is safety-related or not.

Don't worry about the `package Example` yet, this is explained much
later in the [Packages](TUTORIAL-PACKAGE.md) tutorial.

Attributes have types, and the TRLC language provide a bunch of basic
built-in types: `Boolean`, `Integer`, `Decimal`, `String`,
[`Markup_String`](TUTORIAL-ADVANCED.md) and
[`Token`](TUTORIAL-ADVANCED.md); and a way to create user-defined
enumeration types.

We can then start to define requirements for our software project in a
`car.trlc` file:

```
package Example

Requirement shape {
  description = "Our car shall have four wheels."
  critical    = false
}

Requirement safety {
  description = "Our car shall not explode."
  critical    = true
}
```
Here we've written two requirements, `shape` and `safety` using
the `Requirement` type we've been given.

## Adding documentation

There are two ways you can add documentation to TRLC. There are
comments and descriptions. Comments can be placed anywhere and they
are completely ignored by the tools:

```
// This is the main requirements type
type Requirement {
  description String
  critical    Boolean
}
```

Descriptions are optional text strings that can be placed after some
names. They do not have any semantic impact on anything, but they are
exposed by the API.

```
type Requirement {
  description "Main body of the requirement"
    String

  critical "If true, then this is a safety related requirement"
    Boolean
}
```

In Python terms, they are very similar to a docstring. Not doing
anything when running the program, but used by other tools e.g. pydoc.

## Using the tools

The TRLC tools are useful to check if the requirements are well
formed. So far they are, but lets add another requirement:

```
Requirement fuel {
  description = "The car shall not use any fossil fuels."
}
```

If we run the tools, we will find out there is a problem:

```
$ trlc requirements_dir
Requirement fuel {
            ^^^^ car.trlc:13: error: required component critical (see model.rsl:5) is not defined
```

In this case the problem is that the required field critical has not
been provided.

## Default values

One way to fix this is to provide `critical` in every requirement. If
omitting it should be allowed, declare an explicit default value in the
model. Use `null` when an omitted value should mean "not specified":

```
type Requirement {
  description String
  critical Boolean = null
}
```

Now the `fuel` requirement can omit `critical`, and its value will be
`null`. An explicit Boolean assignment in the `.trlc` file overrides the
default.

Alternatively, use a non-null default when omission should supply a
specific value. Non-null defaults must match the component's type:

```
type Requirement {
  description String  = "hi"
  critical    Boolean = false
}
```

With this model, an omitted `description` becomes `"hi"` and an omitted
`critical` becomes `false`. Explicit assignments still override these
defaults. A component without a default remains required unless it is
frozen.

Null defaults are supported for every record component type, including
arrays. The literal `null` is allowed as the whole component default, not
as an explicit object assignment or inside an array or tuple aggregate.

As a shorthand, `critical optional Boolean` means the same as
`critical Boolean = null`. Do not combine `optional` with an explicit
default, including `= null`.

## Freezing

If you want a value that can never be changed by object declarations,
use `freeze`:

```
type Critical_Requirement extends Requirement {
  freeze critical = true
}
```

Note that this is _not_ a default: it is permanently set in stone. If
you ever attempt to set `critical` in a `Critical_Requirement` then
you will get an error.
