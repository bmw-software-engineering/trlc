# MdUnionTupleTest

## REQ_MIXED_ARRAY

| identifier | REQ_MIXED_ARRAY |
|------------|-----------------|
| type       | Requirement     |

### description
An array containing both a record reference and a tuple value

### targets
MdUnionTupleTest.existing, 123@1

<hr>

## REQ_MIXED_ARRAY_INVALID

| identifier | REQ_MIXED_ARRAY_INVALID |
|------------|--------------------------|
| type       | Requirement              |
| description| An entry that matches neither the record reference nor the tuple shape |
| targets    | MdUnionTupleTest.existing, not_valid@@@ |
